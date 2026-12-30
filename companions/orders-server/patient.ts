/** web3.js asks for a subscription again the moment it fails. On a socket that a node has just cut (it takes the call and drops it at once: full, or starting again) every call fails without waiting, so that goes round for ever and
 *  nothing else in the process runs again, the news that the socket is closed and the server's own watchdog among it. Here a call that fails waits first: the news comes, and web3.js makes a new socket after its second. */
export const RETRY_MS = 250;
export function patient(ws: { call: (...a: any[]) => Promise<unknown> }) {
  if (typeof ws?.call !== "function") throw new Error("this web3.js asks its socket in another way");
  const call = ws.call.bind(ws); ws.call = (...a) => call(...a).catch((e: unknown) => new Promise((_, no) => setTimeout(() => no(e), RETRY_MS)));
}
