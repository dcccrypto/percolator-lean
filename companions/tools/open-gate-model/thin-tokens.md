# What a late-price bot takes from the pool of a real thin token

Fifteen Solana tokens, prices from their own pools, about two hours of one evening (24 Dec 2026), recorded by us; the recording is not in the tree. A model, not a run on the programs.
The bot fills at the mark, half the pool per order, spread 100 bps, gate 30 bps, a post every 5 s made from an average of about 10 s. Each token is played with the rule (1,296 tried) that was best on the 14 others.
It does not move the price itself, has no size limit from the cap and sees the pools without delay. "after" is the same bot when an order fills at the first price made after it (`docs/open-gate-later-price.md`), which is not in this version.

| token | hours | before | trades | after | trades |
|---|---|---|---|---|---|
| USELESS | 2.0 | +0.00 | 0 | +0.00 | 0 |
| CLAUDIA | 2.0 | -0.07 | 7 | +0.00 | 0 |
| mihao | 2.0 | +3.71 | 6 | +0.00 | 0 |
| Punch | 2.0 | +0.34 | 3 | +0.00 | 0 |
| AgenC | 2.0 | -0.47 | 8 | +0.00 | 0 |
| TWO | 2.0 | +2.18 | 8 | +0.00 | 0 |
| JOB | 2.0 | +42.74 | 87 | +0.00 | 0 |
| Imagine | 2.0 | +86.21 | 98 | +0.00 | 0 |
| ZReaL | 2.0 | +6.58 | 13 | +0.00 | 0 |
| KM | 2.0 | +8.56 | 15 | +0.00 | 0 |
| MEOWI | 2.0 | +14.70 | 11 | +0.00 | 0 |
| Qavvi | 2.0 | +61.58 | 83 | -3.50 | 1 |
| Cheese | 2.0 | +28.90 | 36 | +0.00 | 0 |
| Grinch | 2.0 | +55.05 | 43 | +0.00 | 0 |
| DOUGH | 2.0 | +38.40 | 44 | -0.91 | 2 |
before: mean +23.227 % of the pool a token in 2.0 h (standard error 7.122)
after d=1: mean -0.294 % of the pool a token in 2.0 h (standard error 0.237)
