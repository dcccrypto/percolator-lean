/** Helper of orders-server-unit: web3.js with subscriptions at a node on this machine. The node takes the socket and cuts it at once: says that it is alive after a few of them; without `patient` it never comes that far.
 *  With `first` the node answers a subscription and sends its first news in the same write: says whether that news arrived. */
import WebSocket from "ws";
import { Connection, PublicKey } from "@solana/web3.js";
import { patient } from "../orders-server/patient.js";
void (async () => {
if (process.argv[3] === "first") {
  const node = new ((WebSocket as any).WebSocketServer ?? (WebSocket as any).Server)({ port: 0, host: "127.0.0.1" }); node.on("connection", (w: any) => w.on("message", (d: any) => { const r = JSON.parse(String(d)); if (!/Subscribe$/.test(r.method)) return;
    w._socket.cork(); w.send(JSON.stringify({ jsonrpc: "2.0", id: r.id, result: 7 })); w.send(JSON.stringify({ jsonrpc: "2.0", method: "accountNotification", params: { subscription: 7, result: { context: { slot: 1 }, value: { data: ["", "base64"], executable: false, lamports: 1, owner: "11111111111111111111111111111111", rentEpoch: 0 } } } })); w._socket.uncork(); })); await new Promise((ok) => node.on("listening", ok));
  const c = new Connection("http://127.0.0.1:1", { wsEndpoint: `ws://127.0.0.1:${node.address().port}`, commitment: "processed" }); if (process.argv[2] === "patient") patient(c);
  let got = 0; c.onAccountChange(PublicKey.default, () => got++); setTimeout(() => { console.log(got ? "news arrived" : "news lost"); process.exit(0); }, 2_000); return;
}
let n = 0; const s = new ((WebSocket as any).WebSocketServer ?? (WebSocket as any).Server)({ port: 0, host: "127.0.0.1" }); s.on("connection", (w: any) => { n++; w.terminate(); }); await new Promise((ok) => s.on("listening", ok));
let failed = 0; console.error = () => { if (++failed > 50_000) process.exit(3); }; const c = new Connection("http://127.0.0.1:1", { wsEndpoint: `ws://127.0.0.1:${s.address().port}`, commitment: "processed" }); if (process.argv[2] === "patient") patient(c);
c.onSlotChange(() => {}); c.onLogs(PublicKey.default, () => {}); c.onAccountChange(PublicKey.default, () => {});
setInterval(() => { if (n >= 3) { console.log(`alive after ${n} sockets, ${failed} failed calls`); process.exit(0); } }, 100);
})();
