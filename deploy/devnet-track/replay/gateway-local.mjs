// gateway-local.mjs PORT UPSTREAM : the devnet RPC gateway's own code in front of a local validator, with the devnet limits. No websocket, like the real one towards its clients.
import { makeGateway } from '/Users/khubair/leanmig/svc/rpc-gateway/gateway.mjs';
const [port, up] = process.argv.slice(2);
const g = makeGateway({ port: Number(port), upstreams: [up], WebSocketImpl: null, featuresFile: '/dev/null', upstreamFile: undefined, log: () => {},
  request: async (url, body) => { const r = await fetch(url, { method: 'POST', headers: { 'content-type': 'application/json' }, body }); return { status: r.status, text: await r.text() }; } });
if (g?.listen) await g.listen(); console.log('up');
