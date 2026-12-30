/** Helper of orders-server-unit: web3.js with subscriptions, and a node that takes the socket and cuts it at once. Says that it is alive after a few of them; without `patient` it never comes that far. */
import WebSocket from "ws";
import { Connection, PublicKey } from "@solana/web3.js";
import { patient } from "../orders-server/patient.js";
void (async () => {
let n = 0; const s = new ((WebSocket as any).WebSocketServer ?? (WebSocket as any).Server)({ port: 0, host: "127.0.0.1" }); s.on("connection", (w: any) => { n++; w.terminate(); }); await new Promise((ok) => s.on("listening", ok));
let failed = 0; console.error = () => { if (++failed > 50_000) process.exit(3); }; const c = new Connection("http://127.0.0.1:1", { wsEndpoint: `ws://127.0.0.1:${s.address().port}`, commitment: "processed" }); if (process.argv[2] === "patient") patient((c as any)._rpcWebSocket);
c.onSlotChange(() => {}); c.onLogs(PublicKey.default, () => {}); c.onAccountChange(PublicKey.default, () => {});
setInterval(() => { if (n >= 3) { console.log(`alive after ${n} sockets, ${failed} failed calls`); process.exit(0); } }, 100);
})();
