/** The durable log of a server (DESIGN rule 5): append-only JSON lines, each with a checksum, one fsync per record. A torn last line (crash in the middle of a write) is dropped; a bad line in the middle is an error. */
import fs from "node:fs";
import { dirname } from "node:path";
import { createHash } from "node:crypto";
import type { Journal, Rec } from "./types.js";

const sum = (body: string) => createHash("sha256").update(body).digest("hex").slice(0, 16);
const line = (r: Rec) => { const body = JSON.stringify(r); return `${sum(body)} ${body}\n`; };
const parse = (l: string): Rec | undefined => { const i = l.indexOf(" "); if (i !== 16) return undefined; const body = l.slice(17); if (sum(body) !== l.slice(0, 16)) return undefined; try { return JSON.parse(body); } catch { return undefined; } };

export class MemJournal implements Journal {
  recs: Rec[] = []; appends = 0;
  append(r: Rec) { this.recs.push(JSON.parse(JSON.stringify(r))); this.appends++; }
  load() { return this.recs.map((r) => JSON.parse(JSON.stringify(r))); }
}
export class FileJournal implements Journal {
  private fd: number;
  constructor(private path: string) {
    this.fd = fs.openSync(path, "a+");
    try { const had = this.read(); fs.ftruncateSync(this.fd, had.good); this.size = had.good; } catch (e) { try { fs.closeSync(this.fd); } catch { /* gone anyway */ } throw e; }   // no descriptor is left behind when the file cannot be read   // a torn last line goes, so the next record does not stick to it
    try { const d = fs.openSync(dirname(path), "r"); fs.fsyncSync(d); fs.closeSync(d); } catch { /* the directory entry of a new file: best effort */ }
  }
  private size = 0;
  /** bytes, not characters: `good` is where the last whole line ends */
  private read(): { recs: Rec[]; good: number } {
    const buf = fs.readFileSync(this.path), recs: Rec[] = []; let good = 0, at = 0;
    while (at < buf.length) {
      const nl = buf.indexOf(10, at); if (nl < 0) break;                          // no newline: torn
      const r = parse(buf.subarray(at, nl).toString("utf8")); if (!r) { if (nl + 1 < buf.length) throw new Error(`journal ${this.path}: bad line in the middle at ${at}`); break; }
      recs.push(r); at = nl + 1; good = at;
    }
    return { recs, good };
  }
  /** on a failed write the file is cut back to its last whole record, so that the next one does not stick to a torn one */
  append(r: Rec) {
    const b = Buffer.from(line(r)); try { let n = 0; while (n < b.length) n += fs.writeSync(this.fd, b, n); fs.fsyncSync(this.fd); this.size += b.length; }
    catch (e) { try { fs.ftruncateSync(this.fd, this.size); } catch { /* nothing more to do */ } throw e; }
  }
  load() { return this.read().recs; }
  close() { fs.closeSync(this.fd); }
}
