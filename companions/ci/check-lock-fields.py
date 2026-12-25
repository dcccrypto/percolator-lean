#!/usr/bin/env python3
"""The keys and the date of a locked pool (RiskController op 23) are written in two places only: InitRisk, which makes the pool, and `writeLock`.

A pool is locked while bytes 136 to 167 (riskAuth) and 200 to 231 (riskKey) of its cfg are zero; bytes 424 to 431 then hold the time until which its money stays.
Every function of the program's two source files that names one of these fields has to be in the list below, so a new reader or writer has to be looked at; and no
write goes into a cfg at a plain number. This is a check of the text, not a proof: e2e/rw/lock.ts "every" sends each instruction to the real program and compares the bytes."""
import os, re, sys
C = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "Companions")
LOCK = {"isLocked", "checkLocker", "writeLock"}
MAY = {"riskAuth": LOCK | {"handleInit", "handleSetDials"},                    # InitRisk writes it, SetDials reads it
       "riskKey": LOCK | {"initReportKey", "handleReport"},                     # initReportKey is a part of InitRisk; Report reads it
       "reportTtl": {"writeLock", "checkLock", "checkStay", "handleInit", "reportFresh"}}  # reportFresh and the last two of the lock read it
CALLS = {"writeLock": {"handleLock"}, "initReportKey": {"handleInit"}}         # who may use the two writers
bad = []
for f in ("RiskController.lean", "PoolOrders.lean"):
    where = "?"; text = re.sub(r"/-.*?-/", lambda x: "\n" * x.group().count("\n"), open(os.path.join(C, f)).read(), flags=re.S)
    for n, line in enumerate(text.split("\n"), 1):
        line = line.split("--")[0]; d = re.match(r"\s*(?:@\[[^\]]*\]\s*)?(?:private )?(def|theorem|example)\s*(\w*)", line)
        if d: where = d.group(2) if d.group(1) == "def" else "proof"
        if where == "proof": continue
        for k, ok in MAY.items():
            if re.search(r"\bCfgOff\.%s\b" % k, line) and where not in ok: bad.append(f"{f}:{n} {where} names {k}: {line.strip()}")
        for k, ok in CALLS.items():
            if re.search(r"\b%s\b" % k, line) and where not in ok | {k}: bad.append(f"{f}:{n} {where} calls {k}")
        if re.search(r"(store|[cC]opy|mem|write)\w*\s+\(?(cData|AccountView\.dataPtr rcfg)\)?\s*\+?\s*\d", line): bad.append(f"{f}:{n} {where} writes into the cfg at a number: {line.strip()}")
print("\n".join(bad) if bad else "ok: riskAuth, riskKey and reportTtl are written by InitRisk and Lock only"); sys.exit(bool(bad))
