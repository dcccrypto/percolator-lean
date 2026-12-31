import fs from "node:fs";

/**
 * PART=k/N runs one of N parts of a suite; CI runs the parts side by side. Every name is in exactly one part: those in ci-seconds.json (seconds of a
 * CI run), the longest first, each into the part with the least so far; any other name goes round the parts, in the order in which the suite asks.
 * Without PART everything runs.
 */
export function inPart(table: "servers" | "orders"): (name: string) => boolean {
  const [PART, PARTS] = (process.env.PART ?? "0/1").split("/").map(Number) as [number, number];
  if (!(PARTS >= 1 && PART >= 0 && PART < PARTS)) throw new Error(`PART=${process.env.PART}: want k/N with 0 <= k < N`);
  const seconds = JSON.parse(fs.readFileSync("e2e/rw/ci-seconds.json", "utf8"))[table] as Record<string, number>;
  const partOf = new Map<string, number>(), load = Array<number>(PARTS).fill(0);
  for (const [name, s] of Object.entries(seconds).sort((a, b) => b[1] - a[1] || (a[0] < b[0] ? -1 : 1))) { const k = load.indexOf(Math.min(...load)); partOf.set(name, k); load[k] += s; }
  let unlisted = 0;
  return (name) => (partOf.get(name) ?? unlisted++ % PARTS) === PART;
}
