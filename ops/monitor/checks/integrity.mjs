// Check (d): program integrity. For each program in the manifest: the bytes on chain are the certified bytes and the upgrade
// authority is the expected one.
//   - Program account must be an upgradeable-loader Program (variant 2) pointing at a ProgramData account (variant 3).
//   - sha256(ProgramData[45 .. 45+len]) == manifest sha256, and every byte after len is zero (a "tail" is unexplained code).
//   - ProgramData.authority == manifest upgradeAuthority; a manifest authority of null/"burned" means the program MUST be
//     non-upgradeable (Option::None). An unspecified authority is a WARN: the release manifest must state a policy.
//   - An authority that differs from the one seen on the previous pass is CRIT even if it matches nothing in the manifest.
// DUPLICATE (on purpose) of the logic in deploy/verify-onchain.mjs of the deploy lane; to be unified later. No dependency on it.
//
// Cost: per pass 1 getMultipleAccounts (Program accounts) + 1 getMultipleAccounts with dataSlice [0,45) of the ProgramData
// accounts. The full ELF (up to ~115 kB per program) is fetched only when the ProgramData deploy slot changed since the last hash,
// on the first pass, or every `integrityRefetchSec` seconds.
import crypto from "node:crypto";
import { parseProgramAccount, parseProgramDataHeader, PROGRAMDATA_HEADER } from "../../lib/layout.mjs";
import { ok, warn, crit } from "../result.mjs";

const C = "integrity";
const sha256 = (b) => crypto.createHash("sha256").update(b).digest("hex");

export async function checkIntegrity(ctx) {
  const out = [], progs = Object.values(ctx.cfg.programs);
  if (!progs.length) return [warn(C, "INTEG_NO_PROGRAMS", "manifest", "manifest lists no programs: integrity was not checked")];
  const st = (ctx.state.integrity ??= {});
  const now = ctx.opts.nowMs ?? Date.now();
  const pRead = await ctx.rpc.getMultiple(progs.map((p) => p.id)), pAccs = pRead.accounts; // (ctx.rpc records the slot of every read: the generic stale-read rule covers it)
  const heads = [];
  for (let i = 0; i < progs.length; i++) {
    const p = progs[i], a = pAccs[i];
    if (!a) { out.push(crit(C, "INTEG_PROGRAM_MISSING", p.name, `program ${p.name} ${p.id} does not exist on chain`, { program: p.id })); heads.push(null); continue; }
    const pa = parseProgramAccount(a.data);
    if (!a.executable || !pa) { out.push(crit(C, "INTEG_NOT_UPGRADEABLE_LOADER", p.name, `${p.name} ${p.id} is not an upgradeable-loader program account (owner ${a.owner})`, { program: p.id })); heads.push(null); continue; }
    heads.push(pa.programData);
  }
  const idx = heads.map((h, i) => (h ? i : -1)).filter((i) => i >= 0);
  const hRead = idx.length ? await ctx.rpc.getMultiple(idx.map((i) => heads[i]), { dataSlice: { offset: 0, length: PROGRAMDATA_HEADER } }) : { accounts: [], slot: null }, hAccs = hRead.accounts;
  let okCount = 0;
  for (let k = 0; k < idx.length; k++) {
    const p = progs[idx[k]], pdKey = heads[idx[k]], ha = hAccs[k], data = { program: p.id, programData: pdKey };
    const hdr = ha ? parseProgramDataHeader(ha.data) : null;
    if (!hdr) { out.push(crit(C, "INTEG_PROGRAMDATA_INVALID", p.name, `${p.name}: ProgramData ${pdKey} missing or malformed (program closed?)`, data)); continue; }
    const prev = (st[p.id] ??= {});
    let bad = 0;
    // authority
    if (p.upgradeAuthority === undefined) out.push(warn(C, "INTEG_AUTH_UNSPECIFIED", p.name, `${p.name}: manifest does not state an upgrade authority policy (on chain: ${hdr.authority ?? "none (immutable)"})`, { ...data, authority: hdr.authority }));
    else if (p.upgradeAuthority !== hdr.authority) { bad++; out.push(crit(C, "INTEG_AUTH_MISMATCH", p.name, `${p.name}: upgrade authority is ${hdr.authority ?? "NONE (immutable)"} but the manifest expects ${p.upgradeAuthority ?? "NONE (burned)"}`, { ...data, authority: hdr.authority, expected: p.upgradeAuthority })); }
    if (prev.authority !== undefined && prev.authority !== (hdr.authority ?? "none") && p.upgradeAuthority === undefined) { bad++; out.push(crit(C, "INTEG_AUTH_CHANGED", p.name, `${p.name}: upgrade authority changed from ${prev.authority} to ${hdr.authority ?? "none"} since the last pass`, data)); }
    prev.authority = hdr.authority ?? "none";
    // bytes
    if (!p.sha256 || !p.len) { out.push(warn(C, "INTEG_NO_HASH", p.name, `${p.name}: manifest has no sha256/len: bytes were not checked`, data)); continue; }
    const recheck = prev.slot === undefined || prev.slot !== hdr.slot.toString() || prev.hashOk !== true || now - (prev.hashedAtMs ?? 0) > ctx.th.integrityRefetchSec * 1000;
    if (recheck) {
      // The FULL read is a read like the header: it can be served by another node than the header was (load-balanced url, a failover between the two calls).
      // A lagging node still holds the PRE-upgrade bytes: hashing them would count a replaced program OK (and cache that for an hour), or clear INTEG_HASH_MISMATCH.
      // So the full read counts only when it is the very deploy the header names: its own header (bytes 0..45) must parse and carry the same deploy slot as
      // `hdr` (read just before), and the read itself must not be behind the Clock. Otherwise nothing is hashed, nothing is cached, `prev` is left as it was,
      // and the program is not counted OK (incomplete: the alert router resolves nothing). The read's slot is recorded by ctx.rpc, so the generic rule applies as well.
      const fullRead = await ctx.rpc.getAccount(pdKey), full = fullRead.account, fh = full ? parseProgramDataHeader(full.data) : null;
      const fullBehind = fullRead.slot === null || fullRead.slot === undefined || (await ctx.clock()).slot - fullRead.slot > BigInt(ctx.th.snapshotLagSlots);
      if (!fh || fh.slot !== hdr.slot || fullBehind) {
        out.push(warn(C, "INTEG_READ_INCONSISTENT", p.name, `${p.name}: the full ProgramData read ${!fh ? (full ? "has no valid ProgramData header" : "found no account") : fh.slot !== hdr.slot ? `is deploy slot ${fh.slot} but the header read just before says ${hdr.slot}` : "is too far behind the Clock"}${fullBehind && fh && fh.slot === hdr.slot ? ` (slot ${fullRead.slot ?? "unknown"})` : ""}${fullRead.endpoint ? ` (served by ${fullRead.endpoint})` : ""}: two different nodes (or one lagging node) answered. The bytes were NOT hashed and nothing was cached; the program is not counted OK and no integrity alert is cleared by this pass (RB-6)`, { ...data, headerSlot: hdr.slot, fullSlot: fh?.slot ?? null, readSlot: fullRead.slot, incomplete: true }));
        continue;
      }
      const elf = full.data.subarray(PROGRAMDATA_HEADER, PROGRAMDATA_HEADER + p.len);
      const tail = full.data.subarray(PROGRAMDATA_HEADER + p.len);
      const h = sha256(elf);
      prev.slot = hdr.slot.toString(); prev.hashedAtMs = now; prev.hash = h;
      prev.hashOk = elf.length === p.len && h === p.sha256 && tail.every((x) => x === 0);
      prev.reason = elf.length !== p.len ? `ProgramData holds ${full.data.length - PROGRAMDATA_HEADER} B, manifest len ${p.len}` : h !== p.sha256 ? `sha256 ${h.slice(0, 16)}... != certified ${p.sha256.slice(0, 16)}...` : !tail.every((x) => x === 0) ? "non-zero bytes after the certified length" : "";
    }
    if (!prev.hashOk) { bad++; out.push(crit(C, "INTEG_HASH_MISMATCH", p.name, `${p.name}: on-chain bytes are NOT the certified build: ${prev.reason} (deploy slot ${hdr.slot})`, { ...data, onchain: prev.hash, certified: p.sha256 })); }
    if (!bad) okCount++;
  }
  out.push(ok(C, "INTEG_SUMMARY", "programs", `${okCount}/${progs.length} programs match the manifest (hash and upgrade authority)`, { ok: okCount, total: progs.length }));
  return out;
}
