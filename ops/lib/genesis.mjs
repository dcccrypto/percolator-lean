// Well-known cluster genesis hashes, and the rule for which RPC urls may be trusted without one.
export const GENESIS = {
  "mainnet-beta": "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d",
  devnet: "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG",
  testnet: "4uhcVJyU9pJkvQyS88uRDiswHXSCkY3zQawwpjk2NsNY",
};
export const CLUSTERS = ["devnet", "testnet", "mainnet-beta", "localnet"];
export const isLoopback = (u) => { try { const h = new URL(u).hostname; return h === "127.0.0.1" || h === "localhost" || h === "[::1]" || h === "::1"; } catch { return false; } };

/** The genesis hash the monitor must pin every RPC endpoint to. Throws (a startup error, exit 64) when none can be determined for a
 *  non-loopback endpoint: a manifest without `genesisHash` used to switch the per-endpoint cluster check off without a word, so a failover
 *  could read another cluster's accounts and report them as healthy.
 *  - the manifest's genesisHash wins; --cluster must agree with it;
 *  - no genesisHash: --cluster devnet|testnet|mainnet-beta supplies it;
 *  - neither: only allowed when EVERY url is a loopback address (local validator / surfpool, whose genesis is unique to that run). */
export function resolveGenesis({ manifestGenesis, cluster, urls }) {
  if (cluster !== undefined && !CLUSTERS.includes(cluster)) throw new Error(`unknown --cluster ${cluster} (one of ${CLUSTERS.join(", ")})`);
  const fromCluster = cluster && cluster !== "localnet" ? GENESIS[cluster] : null;
  if (manifestGenesis) {
    if (fromCluster && fromCluster !== manifestGenesis) throw new Error(`--cluster ${cluster} (genesis ${fromCluster}) but the manifest's genesisHash is ${manifestGenesis}: the manifest is for another cluster`);
    return manifestGenesis;
  }
  if (fromCluster) return fromCluster;
  if (cluster === "localnet" || urls.every(isLoopback)) {
    if (!urls.every(isLoopback)) throw new Error("--cluster localnet but an RPC url is not a loopback address");
    return null; // loopback only: nothing to pin against, nothing else to fail over to
  }
  throw new Error("the manifest has no genesisHash and --cluster (or MONITOR_CLUSTER) is not set: with a non-loopback RPC url the per-endpoint cluster check would be OFF and a failover could read another cluster. Add genesisHash to the manifest or pass --cluster devnet|testnet|mainnet-beta");
}
