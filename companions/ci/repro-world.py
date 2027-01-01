# CI only: lets the environment make the scene worlds use a config that keeps (KEEP=1 is in the sources; VKEEP=1 is for the round 1 scripts)
def patch(p, a, b):
    s = open(p).read()
    assert s.count(a) == 1, a
    open(p, "w").write(s.replace(a, b))
patch("e2e/litesvm/launcherworld.ts", "{}), [this.lcfg, this.registry, this.admin]);\n  }\n",
    "{}), [this.lcfg, this.registry, this.admin]);\n    if (process.env.VKEEP === \"1\") this.fourParts(this.relay, { keepsAtEnd: true, liquidity: { bps: 0n, riskController: this.relay } });\n  }\n")
# after the end of a config that keeps nobody closes the market: the older row that closes it expects a refusal
patch("e2e/litesvm/bufferend.ts", 'W.must(W.closeMarketIx(M, p.l.creator.publicKey)); check("BE1.and-the-market-closes", W.get(M) === null);',
    'if (process.env.KEEP === "1") check("BE1.and-the-market-stays", !W.send(W.closeMarketIx(M, p.l.creator.publicKey), []).ok && W.get(M) !== null); else { W.must(W.closeMarketIx(M, p.l.creator.publicKey)); check("BE1.and-the-market-closes", W.get(M) === null); }')
