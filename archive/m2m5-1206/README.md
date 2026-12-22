Models from the 4-6 Dec port (stake, NFT, tranche, bond). Not deployed and not built. They import `Verify.T6ShareMath`,
`Verify.HandlerFrames` and `Verify.MainnetFacts`, which upstream has deleted. Moved here so `scripts/check_orphans.py` passes.
