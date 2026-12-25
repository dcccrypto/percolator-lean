/**
 * Resting orders on the price servers (limit, stop loss, take profit). DESIGN.md in the lane is the spec; this file is the contract that tests and the
 * server hook are written against. No network, no clock of its own, no chain: everything comes in as an argument.
 */
import type { PublicKey } from "@solana/web3.js";
import type { Signed } from "../orders-server/rules.js";

/** One reading of one market by ONE server: the exchange's own time in ms, the price (1e-6 USD) and the market's mark at that moment. */
export type Reading = { at: number; px: bigint; mark: bigint };

/** Rule 2 ("not on one bad tick"). A trigger is reached on a server only when the run of its newest readings that ALL satisfy it has at least `readings`
 *  readings, lasts at least `ms`, and has no gap longer than `maxGap` between two readings. With `needMark` the mark of every reading of the run must
 *  satisfy it too. */
export type Rule = { readings: number; ms: number; maxGap: number; needMark: boolean;
  /** if the orders that would fire close more than this share of the seats' open interest on one side of the market (0..1), the run must be `cascadeFactor` times longer and all three servers must be armed */
  cascadeShare: number; cascadeFactor: number };
export const PUBLIC_RULE: Rule = { readings: 3, ms: 2000, maxGap: 1000, needMark: false, cascadeShare: 0.25, cascadeFactor: 3 };
export const USER_RULE: Rule = { readings: 4, ms: 6000, maxGap: 3000, needMark: true, cascadeShare: 0.25, cascadeFactor: 3 };

/** Rule 7. `minUsd` in 1e-6 USD, as the servers' `minUsd`. */
export type Limits = { perSeat: number; perPool: number; minUsd: bigint };
export const LIMITS: Limits = { perSeat: 10, perPool: 20_000, minUsd: 1_000_000n };

/** What the chain says about one seat now (the server reads it from the seat account and the portfolio). `position`: contracts of the pool's market, long > 0,
 *  short < 0, 0 = none. `exists` false: the seat account is gone (CloseSeat). */
export type SeatView = { exists: boolean; slot: bigint; keys: { key: PublicKey; end: bigint }[]; wallet: PublicKey; restBase: bigint; restUsed: bigint; asked: boolean; position: bigint;
  /** the market's open interest of the side that the seat's position is on, in contracts (for the cascade rule); 0n if not known */ sideOi: bigint };

export type EndWhy = "filled" | "cancelled" | "position" | "side" | "seat" | "key" | "expired" | "failed" | "burnt";
/** `waiting`: held, trigger not reached. `armed`: this server's run is complete. `firing`: quorum, a fill is being built. `sent`: a fill is on its way. */
export type State = "waiting" | "armed" | "firing" | "sent" | "done" | "cancelled" | "ended";
export type Info = { id: string; s: Signed; state: State; why?: EndWhy; armedBy: number[]; receivedAt: number; endedAt?: number };

/** A signed cancel (wire.ts). `all`: every order of the seat that was signed at or before `slot`. */
export type Cancel = { seat: PublicKey; number: bigint; orderHash: Buffer; slot: bigint; all: boolean; key: PublicKey; sig: Uint8Array };

/** Answer to a cancel. `stopped`: this server has never signed a fill for the order and never will. `inflight`: a fill for it was signed here and sent: it can land until its blockhash dies, so
 *  the trader must look at the chain. `unknown`: this server does not hold the order (the cancel is kept, so the order is refused when it comes). */
export type CancelAnswer = { state: "stopped" | "inflight" | "unknown" | "late"; id: string };

/** Durable log. `append` returns only when the record is on disk. Records are JSON-able. */
export type Rec =
  | { k: "O"; pool: string; order: string; sig: string; key: string; portfolio: string; at: number }
  | { k: "C"; pool: string; cancel: string; sig: string; key: string; at: number }
  | { k: "E"; id: string; why: EndWhy; at: number }
  /** a fill was signed here and sent at `at` (ms): after a restart a cancel answers `inflight` until its blockhash is dead */
  | { k: "S"; id: string; at: number };
export interface Journal { append(r: Rec): void; load(): Rec[] }

/** A server's refusal; the same `code`s as IFACE (`form`, `number`, `small`, `key`, `seat`, `busy` ...), plus `side`, `cancelled`, `position`. */
export type RestNo = { code: string; why: string };
