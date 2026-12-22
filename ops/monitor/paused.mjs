// Markets that are NOT served on purpose (devnet 22 Dec: one free RPC budget, so the keeper cranks a capped set and the PushFeed pushers are off).
// Their oracle is stale by design: one WARN PRICE_PAUSED_UNSERVED instead of a CRIT and a STATE_REDUCE_ONLY per market.
//   served file  (opts.servedFile / MONITOR_SERVED_FILE): the keeper's served relay set; a RELAY market that is not in it is paused.
//   paused file  (opts.pausedFile / MONITOR_PAUSED_FILE): market pubkeys paused by choice that have no relay (JSON array, or one pubkey per line, # comments).
// An unreadable or empty file means "no pause logic": every market is judged.
import fs from "node:fs";

export function loadPause(opts = {}) {
  const servedFile = opts.servedFile ?? process.env.MONITOR_SERVED_FILE, pausedFile = opts.pausedFile ?? process.env.MONITOR_PAUSED_FILE;
  let served = null; const listed = new Set();
  if (servedFile) { try { const j = JSON.parse(fs.readFileSync(servedFile, "utf8")); const ms = (Array.isArray(j) ? j : j.markets ?? []).map((x) => x.market ?? x).filter((x) => typeof x === "string"); if (ms.length) served = new Set(ms); } catch { /* unreadable: no served-set logic */ } }
  if (pausedFile) {
    try {
      const raw = fs.readFileSync(pausedFile, "utf8").trim();
      const arr = raw.startsWith("[") ? JSON.parse(raw) : raw.split("\n").map((l) => l.replace(/#.*/, "").trim()).filter(Boolean);
      for (const x of arr) if (typeof x === "string" && x) listed.add(x);
    } catch { /* unreadable: nothing listed */ }
  }
  return { servedFile, pausedFile, served, listed, isPaused: (pubkey, relay) => listed.has(pubkey) || (!!served && !!relay && !served.has(pubkey)) };
}
