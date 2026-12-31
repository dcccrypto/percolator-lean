# Rules of the order servers and robots, proved with awaitproof
`gen.ts` cuts the rules out of `companions/orders-server/rules.ts` and the price robots' `strike.ts` (each place exactly once, or it stops), [awaitproof](https://github.com/0x-SquidSol/awaitproof) turns them into Lean, `Ours/Proof.lean` and `Ours/Rest.lean` prove the claims, `Replay.lean` plays the machine of the proof against the real class.

- `one_number`: of two different orders with one number that one server has signed there is no slot from now on in which both could be filled, whatever comes in, in any order, with restarts between.
- `never_is_never`: once a server has said "never" of an order, nothing that it signed for it can fill any more.
- `price`: whatever one of the three providers says, the two prices lie within what the other two have said.
- `second_signs`, `not_more`: what an honest leader proposes, an honest second signer signs, and it is never more than either of them has.

Each of the planted changes in `gen.ts` (`MUTANTS`) has to make the proof fail. Taken as given: the program fills an order only from its first slot to its last and at most 10 slots after `seen`; a server's slot is never ahead of the chain; after a restart its node is at most 4 slots behind what it signed last; what the chain has refused once never lands.
