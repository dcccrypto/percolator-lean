// A check returns an array of results. severity is OK | WARN | CRIT, code is the stable machine-readable id
// used by alert rules (ops/ALERTS.md), subject names the market / program / service the result is about.
export const SEV = { OK: 0, WARN: 1, CRIT: 2 };
export const mk = (check, code, severity, subject, reason, data = {}) => ({ check, code, severity, subject, reason, data });
export const ok = (check, code, subject, reason, data) => mk(check, code, "OK", subject, reason, data);
export const warn = (check, code, subject, reason, data) => mk(check, code, "WARN", subject, reason, data);
export const crit = (check, code, subject, reason, data) => mk(check, code, "CRIT", subject, reason, data);
export const worst = (rs) => rs.reduce((m, r) => (SEV[r.severity] > SEV[m] ? r.severity : m), "OK");
/** bigint-safe JSON */
export const toJson = (v, space) => JSON.stringify(v, (_k, x) => (typeof x === "bigint" ? x.toString() : x), space);
