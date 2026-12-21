import test from 'node:test';
import assert from 'node:assert/strict';
import { checkCluster, sbpfVersionOfElf, FEATURE_SBPF_V3, GENESIS } from '../check-cluster.mjs';
import { LOADER_V3 } from '../lib/common.mjs';

const featureData = (active) => { const b = Buffer.alloc(9); if (active) { b[0] = 1; b.writeBigUInt64LE(5n, 1); } return b; };
const rentData = () => { const b = Buffer.alloc(17); b.writeBigUInt64LE(2575n, 0); b.writeDoubleLE(1, 8); b[16] = 50; return b; };
function rpcFor({ genesis, featureActive = true, loader = true }) {
  return {
    async getGenesisHash() { return genesis; },
    async call() { return { 'solana-core': '4.4.2' }; },
    async getRent() { return { lamportsPerByteYear: 2575n, exemptionThreshold: 1 }; },
    async getAccount(a) {
      if (a === LOADER_V3) return { slot: 1, account: loader ? { executable: true, data: Buffer.alloc(0), owner: 'x', lamports: 1n } : null };
      if (a === FEATURE_SBPF_V3) return { slot: 1, account: { executable: false, data: featureData(featureActive), owner: 'f', lamports: 1n } };
      return { slot: 1, account: null };
    },
  };
}
const v3 = [{ name: 'p', version: 3 }];
test('ok on devnet genesis with the v3 feature active', async () => {
  const r = await checkCluster(rpcFor({ genesis: GENESIS.devnet }), { cluster: 'devnet', elfs: v3 });
  assert.deepEqual(r.errors, []); assert.equal(r.facts.sbpfV3Active, true); assert.equal(r.facts.rent.rentExempt0, '329600');
});
test('NEG wrong cluster genesis', async () => {
  const r = await checkCluster(rpcFor({ genesis: GENESIS.devnet }), { cluster: 'mainnet-beta', elfs: v3 });
  assert.match(r.errors.join(), /genesis .* is not mainnet-beta/);
});
test('NEG SBPFv3 feature inactive while a v3 ELF is in the release', async () => {
  const r = await checkCluster(rpcFor({ genesis: GENESIS['mainnet-beta'], featureActive: false }), { cluster: 'mainnet-beta', elfs: v3 });
  assert.match(r.errors.join(), /NOT active/);
  const ok = await checkCluster(rpcFor({ genesis: GENESIS['mainnet-beta'], featureActive: false }), { cluster: 'mainnet-beta', elfs: [{ name: 'q', version: 0 }] });
  assert.deepEqual(ok.errors, []);
});
test('NEG loader missing; localnet cannot be a public cluster; non-ELF input', async () => {
  assert.match((await checkCluster(rpcFor({ genesis: GENESIS.devnet, loader: false }), { cluster: 'devnet' })).errors.join(), /loader/);
  assert.match((await checkCluster(rpcFor({ genesis: GENESIS.devnet }), { cluster: 'localnet' })).errors.join(), /public cluster/);
  assert.match((await checkCluster(rpcFor({ genesis: GENESIS.devnet }), { cluster: 'devnet', elfs: [{ name: 'z', version: null }] })).errors.join(), /not an ELF/);
});
test('sbpfVersionOfElf reads e_flags', () => {
  const b = Buffer.alloc(64); b[0] = 0x7f; b[1] = 0x45; b.writeUInt32LE(3, 48);
  assert.equal(sbpfVersionOfElf(b), 3); assert.equal(sbpfVersionOfElf(Buffer.alloc(64)), null);
});
