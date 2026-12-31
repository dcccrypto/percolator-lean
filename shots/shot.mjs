// node shot.mjs OUT BASE WALLET|- JOBS.json : pages with a view-only wallet (a public address, no key: it cannot sign). For a preview without the site's own services, /api and the chart library come from the devnet site.
import fs from "node:fs"; import { chromium } from "playwright"; const LIVE = "https://devnet.percolator.trade";
const [out, base, who, jobsFile] = process.argv.slice(2), jobs = JSON.parse(fs.readFileSync(jobsFile, "utf8")); fs.mkdirSync(out, { recursive: true });
const B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz", bytes = (s) => { let n = 0n; for (const c of s) n = n * 58n + BigInt(B58.indexOf(c)); const h = n.toString(16).padStart(64, "0"); return [...Buffer.from(h, "hex")]; };
const b = await chromium.launch();
async function one(j) {
  const [width, height] = j.size ?? [1440, 900], phone = width < 768, c = await b.newContext({ viewport: { width, height }, isMobile: phone, hasTouch: phone, colorScheme: j.theme ?? "dark" });
  await c.addInitScript((t) => { try { localStorage.setItem("pco-theme", t); localStorage.setItem("perc:tv:debug", "1"); } catch {} }, j.theme ?? "dark");
  if (who !== "-" && !j.nowallet) await c.addInitScript(({ address, bytes }) => {
    const publicKey = new Uint8Array(bytes), chains = ["solana:devnet"], account = { address, publicKey, chains, features: ["solana:signTransaction", "standard:connect"], label: "View only" };
    let on = false; const ls = new Set(), no = async () => { throw new Error("view only: nothing is signed"); };
    const wallet = { version: "1.0.0", name: "View Wallet", icon: "data:image/svg+xml;base64," + btoa('<svg xmlns="http://www.w3.org/2000/svg" width="32" height="32"><rect width="32" height="32" fill="#888"/></svg>'), chains, get accounts() { return on ? [account] : []; },
      features: { "standard:connect": { version: "1.0.0", connect: async () => { on = true; ls.forEach((f) => f({ accounts: [account] })); return { accounts: [account] }; } }, "standard:disconnect": { version: "1.0.0", disconnect: async () => { on = false; } }, "standard:events": { version: "1.0.0", on: (_e, f) => { ls.add(f); return () => ls.delete(f); } }, "solana:signTransaction": { version: "1.0.0", supportedTransactionVersions: ["legacy", 0], signTransaction: no } } };
    const reg = (api) => api.register(wallet);
    try { window.dispatchEvent(new CustomEvent("wallet-standard:register-wallet", { detail: reg })); } catch {}
    window.addEventListener("wallet-standard:app-ready", (e) => { try { reg(e.detail); } catch {} });
    try { localStorage.setItem("walletName", JSON.stringify("View Wallet")); } catch {}
  }, { address: who, bytes: bytes(who) });
  if (!base.startsWith(LIVE)) for (const part of ["/api/**", "/charting_library/**"]) await c.route(base + part, async (r) => { try { await r.fulfill({ response: await r.fetch({ url: r.request().url().replace(base, LIVE), headers: { ...r.request().headers(), origin: LIVE, referer: LIVE + "/" } }) }); } catch { await r.abort().catch(() => {}); } });
  if (j.rpc) await c.route(/\/api\/rpc|devnet\.solana\.com|helius/, async (r) => { let t = r.request().postData() ?? ""; if (j.late && !j.cut) return r.fallback(); if (j.rpc === "silent") return; if (j.rpc === "down") return r.abort(); return r.fulfill({ status: 200, contentType: "application/json", body: '{"jsonrpc":"2.0","id":1,"result":{"context":{"slot":1},"value":null}}' }); });
  if (j.store) await c.addInitScript((m) => { for (const [k, v] of Object.entries(m)) if (localStorage.getItem(k) === null) localStorage.setItem(k, v); }, j.store);
  const p = await c.newPage(), errs = []; p.on("pageerror", (e) => errs.push(String(e).slice(0, 200))); const log = [];
  try {
    await p.goto(base + j.path, { waitUntil: "domcontentloaded", timeout: 45000 });
    if (j.ready) await p.waitForSelector(j.ready, { timeout: 45000, state: "attached" }); await p.waitForTimeout(j.wait ?? 3500);
    if (who !== "-" && !j.nowallet) { const k = p.getByRole("button", { name: /^connect( wallet)?$/i }).first(); if (await k.isVisible().catch(() => false)) { await k.click(); await p.getByText("View Wallet").first().click({ timeout: 8000 }).catch(() => log.push("no wallet row")); await p.waitForTimeout(4000); } }
    for (const s of j.do ?? []) {
      const l = s.sel ? p.locator(s.sel).first() : null;
      if (s.cut) j.cut = true; if (s.click) await l.click({ timeout: 15000 }); if (s.fill !== undefined) await l.fill(String(s.fill)); if (s.focus) await l.focus();
      if (s.key) for (let i = 0; i < (s.times ?? 1); i++) await p.keyboard.press(s.key);
      if (s.tapAt !== undefined) { const r = await l.boundingBox(); phone ? await p.touchscreen.tap(r.x + r.width * s.tapAt, r.y + r.height / 2) : await p.mouse.click(r.x + r.width * s.tapAt, r.y + r.height / 2); }
      if (s.eval) log.push(await p.evaluate(s.eval)); if (s.scroll) await l.scrollIntoViewIfNeeded(); await p.waitForTimeout(s.wait ?? 600);
      if (s.read) log.push(await p.evaluate((ids) => ids.map((i) => { const e = document.querySelector(`[data-testid="${i}"]`); return `${i}=${!e ? "∅" : e.tagName === "INPUT" ? e.value + (e.disabled ? " (off)" : "") + (e.getAttribute("aria-valuetext") ? ` [${e.getAttribute("aria-valuetext")}]` : "") : e.innerText.replace(/\s+/g, " ")}`; }), s.read));
      if (s.shot) await p.screenshot({ path: `${out}/${j.name}-${s.shot}.png` });
    }
  } catch (e) { log.push("FAIL " + String(e).slice(0, 250)); }
  await p.screenshot({ path: `${out}/${j.name}.png`, fullPage: !!j.full }).catch(() => {}); console.log(j.name, JSON.stringify(log), errs.slice(0, 2).join(" | ")); await c.close();
}
const q = [...jobs]; await Promise.all([0, 1].map(async () => { while (q.length) await one(q.shift()); })); await b.close();
