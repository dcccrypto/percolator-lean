#!/usr/bin/env python3
"""Summarise target/scenario-results/*.json into a markdown table; exit 1 when a verdict differs from its expectation
or a scenario is BLOCKED while it should not be (REQUIRE_NO_BLOCKED=1). Usage: python3 -I scripts/results.py [dir]"""
import glob, json, os, sys

d = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(__file__), "..", "target", "scenario-results")
rows = [json.load(open(f)) for f in sorted(glob.glob(os.path.join(d, "*.json")))]
print("| scenario | file | verdict | expected | landed tx | detail |")
print("|---|---|---|---|---|---|")
bad = 0
blocked = 0
for r in rows:
    ok = r["verdict"] == r["expected"] or r["verdict"] == "BLOCKED"
    if r["verdict"] == "BLOCKED":
        blocked += 1
    if not ok:
        bad += 1
    det = (r.get("detail") or "")[:160].replace("|", "/")
    print(f"| {r['id']} | {r['file']} | {r['verdict']} | {r['expected']} | {r['steps']} | {det} |")
print(f"\n{len(rows)} scenarios, {sum(1 for r in rows if r['verdict']=='PASS')} PASS, {sum(1 for r in rows if r['verdict']=='FAIL')} FAIL, {blocked} BLOCKED, {bad} differ from the expected verdict")
if bad or (blocked and os.environ.get("REQUIRE_NO_BLOCKED") == "1"):
    sys.exit(1)
