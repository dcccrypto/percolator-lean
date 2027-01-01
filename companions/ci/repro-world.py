# CI only: lets the environment make the test worlds use a config that keeps
p = "e2e/litesvm/launcherworld.ts"
s = open(p).read()
def sub(a, b):
    global s
    assert s.count(a) == 1, a
    s = s.replace(a, b)
sub("{}), [this.lcfg, this.registry, this.admin]);\n  }\n",
    "{}), [this.lcfg, this.registry, this.admin]);\n    if (process.env.VKEEP === \"1\") this.fourParts(this.relay, { keepsAtEnd: true, liquidity: { bps: 0n, riskController: this.relay } });\n  }\n")
sub("this.must(this.initIx({ liquidity: { bps: LC.FEE_SPLIT.liquidityBps, riskController }, ...o }), [this.lcfg, this.registry, this.admin]);",
    "const keepsAtEnd = o.keepsAtEnd ?? process.env.KEEP === \"1\";\n    this.must(this.initIx({ liquidity: { bps: LC.FEE_SPLIT.liquidityBps, riskController }, ...o, keepsAtEnd }), [this.lcfg, this.registry, this.admin]);")
sub("this.keeps = !!o.keepsAtEnd;", "this.keeps = keepsAtEnd;")
# a caller of a config that keeps names the account that holds the kept part, once there is one
sub("liquidity = this.liquidityOf(l), keep = this.keeps) {\n",
    "liquidity = this.liquidityOf(l), keep = this.keeps) {\n    if (keep && this.rec(l).kept > 0n) t = { ...t, transit: this.rec(l).keptAt };\n")
open(p, "w").write(s)
# the two models: after the end, a config that keeps pays nothing into the buffer
p = "e2e/litesvm/exits.ts"; s = open(p).read()
sub("if (total >= LINE) buffer += (a * 1600n) / 10_000n; else",
    "if (total >= LINE) buffer += process.env.KEEP === \"1\" && status() === RESOLVED ? 0n : (a * 1600n) / 10_000n; else")
open(p, "w").write(s)
p = "e2e/litesvm/buffer-model.ts"; s = open(p).read()
a = "b = tot >= 2000n ? (f * 1600n) / 10_000n : 0n"
assert s.count(a) == 2
s = s.replace(a, "b = tot >= 2000n && !(process.env.KEEP === \"1\" && status === 2) ? (f * 1600n) / 10_000n : 0n")
open(p, "w").write(s)
# after the end of a config that keeps nobody closes the market: the two older rows that close it expect a refusal
p = "e2e/litesvm/exits.ts"; s = open(p).read()
sub('if (buffer === 0n) { W.must(W.closeMarketIx(M, l.creator.publicKey)); hit("the market closes"); }',
    'if (buffer === 0n) { if (process.env.KEEP !== "1") W.must(W.closeMarketIx(M, l.creator.publicKey)); else if (W.send(W.closeMarketIx(M, l.creator.publicKey), []).ok) fail("a market that keeps was closed"); hit("the market closes"); }')
open(p, "w").write(s)
p = "e2e/litesvm/bufferend.ts"; s = open(p).read()
sub('W.must(W.closeMarketIx(M, p.l.creator.publicKey)); check("BE1.and-the-market-closes", W.get(M) === null);',
    'if (process.env.KEEP === "1") check("BE1.and-the-market-stays", !W.send(W.closeMarketIx(M, p.l.creator.publicKey), []).ok && W.get(M) !== null); else { W.must(W.closeMarketIx(M, p.l.creator.publicKey)); check("BE1.and-the-market-closes", W.get(M) === null); }')
open(p, "w").write(s)
