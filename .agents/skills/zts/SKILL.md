---
name: zts
description: >-
  Zeno's Task Scheduler (ZTS) for structuring non-trivial engineering and formal
  verification tasks into bounded, recursively bisected halves with explicit
  agent-hour estimates, green-checkpoint watchdogs, and predicted-versus-actual
  logging in `ZTS.md`. Activate whenever planning, dispatching, or executing any
  multi-step coding or proof task expected to take more than ~5 minutes.
---

# Zeno's Task Scheduler (ZTS)

Prevent long tasks from stalling, blowing context, or discarding partial work by
recursively bisecting every non-trivial task into verifiable halves and recording
predicted-versus-actual calibration in `ZTS.md`.

## The Six Rules

1. **Estimate in agent-hours before starting.**
   - Write down the initial total estimate in **agent-hours** (e.g. `0.40 ah` /
     `24m`) and the per-half split before writing code.
   - **Base case (`<= ~5 min` / `<= 0.08 ah`):** skip bisection — just do it,
     verify, commit, and push.

2. **Bisect everything else into Half 1 and Half 2 — and split into swarmable subtasks when possible.**
   - **Half 1:** a real, live, used simplifying lemma, combinator, refactor, or
     abstraction that makes Half 2 noticeably easier — **never** a stub,
     placeholder, or dead code.
   - If no natural simplifier exists, **Half 1** is instead the **riskiest
     piece**, executed as a spike that still lands as a real, verified lemma or
     working change.
   - **Half 2:** the rest of the task.
   - **Swarmable subtasks:** whenever a half contains **2+ independent,
     frozen-statement leaf subtasks** (e.g., independent helper lemmas,
     `*_bounded`/`*_safe`/`*_requires_owner_signer` obligations, or case-split
     proofs over already-built `.olean`s), freeze their signatures first and
     fan them out in parallel to the local prover swarm (e.g.
     `scripts/lean_prover.py` against local `http://127.0.0.1:8000/v1/chat/completions`
     with `--agents 4 --lean-slots 4 --attempts 1 --max-turns 10 --precheck`).
     Never swarm coupled multi-file refactors or trigger extra `lake build`s
     for the swarm; splice the verified proofs back in, run one single final
     build gate, and log swarm solve count in `ZTS.md`.

3. **Half 1 lands first.**
   - Run all repo gates/checks on Half 1, commit, and push to `main` the moment
     Half 1 is green — **before** touching Half 2.

4. **Recurse symmetrically.**
   - **Forward recursion:** once Half 1 is on `main`, re-estimate Half 2 using
     what you learned. If Half 2 is still `> 5 min`, bisect Half 2 again
     (`Half 2a` + `Half 2b`) — either continuing if well within context/budget
     or handing off to a fresh turn. If Half 2 is now trivial (`<= 5 min`),
     finish and push it directly.
   - **Backward recursion (overrun):** if Half 1 overruns its budget or hits
     unexpected friction, bisect Half 1 into `Half 1a` (what makes `Half 1b`
     easy, or the green subset already done) and `Half 1b`.

5. **Checkpoints, not cancellation.**
   - Arm a self-cancelling watchdog timer for each half's budget boundary.
   - At the budget boundary, do **not** cancel or discard work: commit and push
     whatever is green, park any remaining incomplete diff cleanly to a patch
     file in scratch, re-estimate the remainder, and hand off to the next half.
     Nothing is thrown away.

6. **Maintain `ZTS.md` in each repo.**
   - Append/update one row per task in the repository's `ZTS.md` with:
     1. **Task / Step & Issue(s)**
     2. **First Estimate** (agent-hours, total and `H1 + H2`)
     3. **Split** (`Half 1 | Half 2`)
     4. **Half 1 Actual** (elapsed agent-hours/minutes, commit SHA, `+ins/-del`
        and net LOC)
     5. **Re-estimate after Half 1** (updated agent-hours for Half 2 or `H1b`)
     6. **Half 2 Actual** (elapsed agent-hours/minutes, commit SHA, `+ins/-del`
        and net LOC, or pointer to the follow-up step)
   - Keep a short **Calibration Summary** at the top of `ZTS.md` (seeded from
     observed runs, e.g. fixed CI/hygiene gate floor vs proof/compiler overrun
     multiplier) and use it when setting new estimates.

## Execution Checklist

1. Read the repo's `ZTS.md` calibration summary before estimating.
2. Record the new task row in `ZTS.md` with its **First Estimate (ah)** and
   **Split** before starting (or in the dispatch brief for a writer agent).
3. Set a watchdog timer at the budget boundary (`schedule` with
   `TimerCondition` on the subagent ID when delegating).
4. Execute Half 1 -> run full checks -> update `ZTS.md` (Half 1 actual + Half 2
   re-estimate) -> commit & push Half 1.
5. Recurse on Half 2 (or hand off to a fresh turn if context/budget is spent).
6. On any budget overrun, checkpoint: push what is green, park any unverified
   remainder to scratch, update `ZTS.md` with the backward split & re-estimate,
   and continue cleanly.
