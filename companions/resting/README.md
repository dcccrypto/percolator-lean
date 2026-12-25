# resting/ : limit, stop loss, take profit on the price servers (spec: DESIGN.md of lane resting-orders-1225)
- `book.ts` pure state machine (held, armed, due, cancel, chain, list); `journal.ts` append-only log with checksums; `wire.ts` cancel and list messages; `types.ts` contract and rule numbers.
- Server (`orders-server/server.ts`): config adds `restDir` (journals, one file per pool; default `rest`), `rest: { perSeat, perPool }`; a market entry may say `rule: "public" | "user"` (default user: 4 readings over 6 s and the mark must agree).
- The orders feed reads a market nobody has open only every 5 s; the server calls `/hot` for every pool that holds a live order so its readings come every second. A free node gives 3.8 reads a second in all: 3 to 4 thin tokens with resting orders at once. More needs a keyed node (`OF_READS`).
- Journals are never compacted yet: ~300 bytes an order, ended ones stay for 7 days in memory.
