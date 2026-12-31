/** web3.js asks for a subscription again the moment it fails. On a socket that a node has just cut (it takes the call and drops it at once: full, or starting again) every call fails without waiting, so that goes round for ever and
 *  nothing else in the process runs again, the news that the socket is closed and the server's own watchdog among it. Here a call that fails waits first: the news comes, and web3.js makes a new socket after its second.
 *  That wait is chained to the call, so the answer of a call that works is also handed on a step later, and news that was read together with the answer would come before web3.js has stored the subscription: it drops such news
 *  without a word. So all news is handed on only after what is already waiting to run (`setImmediate`). */
export const RETRY_MS = 250;
export function patient(conn: any) {
  const ws = conn?._rpcWebSocket; if (typeof ws?.call !== "function" || typeof conn._handleServerNotification !== "function") throw new Error("this web3.js asks its socket in another way");
  const call = ws.call.bind(ws); ws.call = (...a: unknown[]) => call(...a).catch((e: unknown) => new Promise((_, no) => setTimeout(() => no(e), RETRY_MS)));
  const tell = conn._handleServerNotification.bind(conn); conn._handleServerNotification = (...a: unknown[]) => void setImmediate(tell, ...a);
}
