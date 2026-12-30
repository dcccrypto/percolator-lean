# one line for a row: python3 rowsum.py OUT
import json,sys
v={}
for l in open(sys.argv[1]):
    x=json.loads(l); v.setdefault(x.get("scene"),x)
e=v.get("evening")
for k,x in v.items():
    if k and k.startswith("fight"): print(json.dumps({a:b for a,b in x.items() if a!="at"}))
if not e and any(k and k.startswith("fight") for k in v): sys.exit(0)
if not e: print("NO ROW", list(v)); sys.exit(0)
a=e["all"]; n=e["callsAtTheNode"]; tot=sum(k for k in n.values()); d=v.get("blocks-dropped",{})
print(json.dumps(dict(relay=e["relay"],ordersPerS=e["ordersPerS"],notFilled=f'{a["notFilled"]}/{a["orders"]}',p50=a["p50"],p95=a["p95"],max=a["max"],closes=f'{e["closes"]["notFilled"]}/{e["closes"]["orders"]}',postsAnOrder=e["postsAnOrder"],callsAnOrder=round(e["relayUpPerS"]/e["ordersPerS"],2),relayUpPerS=e["relayUpPerS"],waitedForTheCap=e["waitedForTheCap"],double=e["doubleFills"],wrong=e["wrongFills"],unknown=e["unknownFills"],dropped=d.get("droppedOnce"),others=d.get("others"),missedHeard=v.get("missed-heard",{}).get("kinds"),relayPosts=e.get("relay_"),atTheNode=n,benchLateMs=e["benchLateMs"],load=e["load"],each10s=e["each10s"])))
