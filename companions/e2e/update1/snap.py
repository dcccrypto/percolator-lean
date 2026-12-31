#!/usr/bin/env python3
"""snap.py OUT.json : one read-only picture of the devnet programs of the first update and of every account they own that the update looks at.
Reads through the gateway with its own label, at most 2 calls a second. Sends nothing. Env RPC (default the gateway), MAN (the live manifest)."""
import base64, gzip, hashlib, json, os, sys, time, urllib.request
RPC = os.environ.get("RPC", "http://127.0.0.1:8821/update1")
MAN = os.environ.get("MAN", "")
LOCAL = os.environ.get("CLUSTER") == "local"; GAP = 0.0 if LOCAL else 0.55
last = 0.0
def rpc(m, p):
    global last
    why = None
    for i in range(6):
        time.sleep(max(0, last + GAP - time.time())); last = time.time()
        try:
            q = urllib.request.Request(RPC, json.dumps({"jsonrpc": "2.0", "id": 1, "method": m, "params": p}).encode(), {"content-type": "application/json"})
            r = json.load(urllib.request.urlopen(q, timeout=90))
            if "error" in r: raise RuntimeError(str(r["error"])[:200])
            return r["result"]
        except Exception as e:
            why = e; time.sleep(3 * (i + 1))
    sys.exit(f"STOP: {m} not read: {type(why).__name__} {why}")
man = json.load(open(MAN)); P = man["programs"]
gen = rpc("getGenesisHash", [])
if (gen != "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG") != LOCAL or LOCAL and not RPC.startswith("http://127.0.0.1:"): sys.exit("STOP: this node is not the one that was asked for")
out = {"at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), "rpc": RPC.split("//")[1].split("/")[0], "slot0": rpc("getSlot", [{"commitment": "confirmed"}]), "programs": {}, "accounts": {}, "lists": {}}
acc = lambda k: rpc("getAccountInfo", [k, {"encoding": "base64", "commitment": "confirmed"}])["value"]
for n, x in P.items():
    a, d = acc(x["id"]), acc(x["programData"])
    if not a or not d: sys.exit(f"STOP: {n} is not there")
    b = base64.b64decode(d["data"][0]); elf = b[45:]
    A = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
    def b58(v):
        z = int.from_bytes(v, "big"); s = ""
        while z: z, r = divmod(z, 58); s = A[r] + s
        return "1" * (len(v) - len(v.lstrip(b"\0"))) + s
    out["programs"][n] = {"id": x["id"], "programData": x["programData"], "points": b58(base64.b64decode(a["data"][0])[4:36]) == x["programData"], "room": len(elf), "lamports": d["lamports"],
        "slot": int.from_bytes(b[4:12], "little"), "authority": b58(b[13:45]) if b[12] else None, "live": x["sha256"], "same": hashlib.sha256(elf[:x["len"]]).hexdigest() == x["sha256"], "restZero": not any(elf[x["len"]:])}
    out["accounts"][x["programData"]] = d; out["accounts"][x["id"]] = a
SIZES = {"percolator": [424], "risk_controller": [472, 80], "insurance_module": [168, 128], "launcher": [272, 544], "feed_relay": [352]}
for n, sizes in SIZES.items():
    for z in sizes:
        r = rpc("getProgramAccounts", [P[n]["id"], {"encoding": "base64", "commitment": "confirmed", "withContext": True, "filters": [{"dataSize": z}]}])
        rows = r["value"]; out["lists"][f"{n}.{z}"] = {"slot": r["context"]["slot"], "keys": [x["pubkey"] for x in rows]}
        for x in rows: out["accounts"][x["pubkey"]] = x["account"]
for k in ("SysvarC1ock11111111111111111111111111111111",): out["accounts"][k] = acc(k)
who = os.environ.get("AUTH") or P["percolator"]["upgradeAuthority"]; out["authority"] = {"key": who, "lamports": rpc("getBalance", [who, {"commitment": "confirmed"}])["value"]}
out["slot1"] = rpc("getSlot", [{"commitment": "confirmed"}])
with gzip.open(sys.argv[1] + ".gz", "wt") as f: json.dump(out, f)
print(out["at"], "slots", out["slot0"], "to", out["slot1"], "| authority", who, out["authority"]["lamports"] / 1e9, "SOL")
for n, p in out["programs"].items(): print(f"  {n:17} {p['live'][:8]} as the list says: {'yes' if p['same'] and p['restZero'] and p['points'] else 'NO'}, room {p['room']}, authority {(p['authority'] or 'none')[:8]}")
for n, l in out["lists"].items(): print(f"  {n:22} {len(l['keys'])} accounts at slot {l['slot']}")
