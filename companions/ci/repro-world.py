# CI only: lets the environment make the test worlds use a config that keeps
p = "e2e/litesvm/launcherworld.ts"
s = open(p).read()
def sub(a, b):
    global s
    assert s.count(a) == 1, a
    s = s.replace(a, b)
sub("[this.lcfg, this.registry, this.admin]);\n  }\n  /** steps 1 and 2",
    "[this.lcfg, this.registry, this.admin]);\n    if (process.env.VKEEP === \"1\") this.fourParts(this.relay, { keepsAtEnd: true, liquidity: { bps: 0n, riskController: this.relay } });\n  }\n  /** steps 1 and 2")
sub("this.must(this.initIx({ liquidity: { bps: LC.FEE_SPLIT.liquidityBps, riskController }, ...o }), [this.lcfg, this.registry, this.admin]);",
    "const keepsAtEnd = o.keepsAtEnd ?? process.env.KEEP === \"1\";\n    this.must(this.initIx({ liquidity: { bps: LC.FEE_SPLIT.liquidityBps, riskController }, ...o, keepsAtEnd }), [this.lcfg, this.registry, this.admin]);")
sub("this.keeps = !!o.keepsAtEnd;", "this.keeps = keepsAtEnd;")
open(p, "w").write(s)
