#!/usr/bin/env python3
"""The second model of a market's money, version 3 (economics-1225). Plain Python, whole numbers, NO tolerance: every compared number must be equal to the last atom.
It is fed only with what people did: each price post of each pusher, deposits, orders with the prices that the servers signed, wishes to close, who asked for which close, withdrawals (also refused ones).
From that it works out the feed's price and limited price, whether a crank counts, the mark, funding, fills, fees, the pool's loss book, leverage steps, forced closes, bankruptcies, the loss buffer and
its shares, the fee split and the end. What the chain says is only compared, never taken over.
usage: model2.py journal.jsonl...    exit 1 if anything differs.

Taken from the journal: at which moment an account was settled (`set` rows; each settlement rounds by one atom at most, and that is worked out). Refused orders and withdrawals are judged too,
with the number of the refusal. Not in the model (a journal that needs it goes red or cannot be made): insurance lent to winners, trades between two traders, resting orders, NFT positions, a creator who changes the settings.
Rules (C = Core percolator-lean a653dcf Percolator/Core/Impl, K = Companions/RiskController.lean, O = Companions/PoolOrders.lean, R = Companions/FeedRelay.lean, F = Companions/PushFeed.lean,
L = Companions/Launcher.lean, I = Percolator/Insurance/Impl; documents: pool-orders.md, funding-known-limits.md, risk-known-limits.md; "no doc" = only the source says it):
  M0 feed: median of the fresh posts (75 slots, 30 s), two within 0.5 % needed; the limited price follows it by 1/1500 a slot, 150 slots at most (F aggregateFeed, limitFeed)
  M1 the mark goes to the limited price by at most 90 bps a crank; if funding is due, up to half of the step stays free for it; small amounts put a crank off (R pricePlanU, crankHoldsU; no doc for the half)
  M2 funding: average premium of fee-paying fills, at most 5 bps in 8 h, paid at each crank as far as the step has room; the rest is carried, at most 3,938 slots' worth (R handleCrank; limits 4 and 6)
  M3 a loss is rounded up, a gain down, for each settlement; a loss takes unpaid gains first; gains are paid only when the pot can pay all of them (C Settle.lean; no doc)
  M4 a fill moves |price - mark| x contracts, rounded up, from the one side to the other (C TradeMoney.lean; no doc)
  M5 trading fee 10 bps, rounded up, for each of both sides, only on contracts that the side opens or takes over (C TradeMoney.lean; docs only name a fee)
  M6 premium: a fill pulls it to its own distance from the mark (at most 90 bps) by its share of the open contracts, at most a quarter (C TradeStep.lean; limit 1)
  M7 price of an order: the worst for the trader of both signed prices and the mark; an exit pays nothing on top, an opening the spread and the crowd fee (O fastPx; doc "price")
  M8 crowd fee: from half of the side's room in a straight line to 2 % at a full side, for the opening part, spread over the order, rounded up (K quoteFee, utilFee; formula: no doc)
  M9 loss book and room: doc "Whoever can move the price"; it forgets a tenth of the pool a day, for up to 365 days a look (until c24: one day, finding ECO-1); the fee looks at the room before the fill, the limit at the room after it (K bookLoss, pfgCap). Margin of an opening: leverage step, and on a side
     that is more than half full, where the pool's position grows, in a straight line up to 100 % (K pfgReq, dynImr); the pool itself must carry a move of a fifth (K lpCovers)
  M10 forced close of a winner: the pool lost more than a fifth of what it has, or its position is worth more than half of it (O lostTooMuch; doc)
  M11 seat under 12.5 % at the mark and at the source: closed at the worse of mark -/+ 0.5 % and source, never for more than its money (O closeOne; doc)
  M12 below zero: the buffer pays, the other side gives up as many contracts; the market ends when the buffer is empty (C Portfolio.close; risk-known-limits 7), then gains are paid in equal parts
  M13 fees: 20 % protocol, 12 % buffer (to the protocol if the buffer has under 20,000 shares or the market is over), the rest creator (L handleDistribute; split: launch terms)
  M14 buffer: first deposit leaves 1,000 dead shares, then shares = amount x all shares / money, down; pay = the smaller of the share now and when asked, down (I Deposit, Request, Withdraw; no doc)
  M15 at the very end what rounding left in the pot goes out as fees (C HandOn.lean; no doc)
  M17 (c30, op 22) a seat whose money and gains, less debts, at the mark are under Core's margin (10 %) is under, whatever the source says; between that and 12.5 % a better source still saves it (O isUnder)
  M18 (c30, op 14) units of the pool that stand for no contract any more go before an order is filled (O clearDeadPool, C ClearPosition); units of a seat go by Core op 13, by anybody
  M19 (c30 with Core baf7946f) a closed dex: a pool or a seat of the controller has a portfolio there, nobody else; a second MakeDex, a wallet's portfolio, a wallet as the other side and a pool in an open dex are refused (O, K cpiInitPortfolio, C ops 0 and 5; docs/closed-dex.md)
  M21 (c32, ops 15, 16, 21) the same for a wish with a worst price: it stays with it; the owner's part goes only if the worse of mark and source holds it, the pool's part whatever it says; the owner may also ask for everything from a wish for everything with a worst price.
  M20 (c31, ops 15, 16, 21) a close by the pool keeps what the owner asked for at any price, and its slot while that can still be filled (150 slots); while the pool closes the seat the owner may ask once more, for everything and at any price (1042 else);
     the close then takes all that the owner asked for, if the worse of mark and source is inside Core's 10 % of the mark and the pool's money carries it, else the pool's part as before (O mayWiden, ownWish, takeOver, withOwn)
  M16 money out: a trader down to the opening margin (20 %) and not while a close is asked; the creator only while no trader holds a position (C WithdrawCollateral, O, K LpWithdraw)
"""
import copy, json, sys
U = 10**6; B = 10**4; DEN = 7_200_000                # DEN: price x rate x slots, in ten-thousandths of a price unit
up = lambda a, b: -(-a // b)
class Red(Exception): pass
# the number that the program must give for a reason of the model (Layout.lean PErr, PoolOrders OErr, RiskController RErr); 107 and 108 differ only in which part of the money is locked
CODES = (('keep the least margin', (108,)), ('units without a contract', ('ArithmeticOverflow',)), ('what stays does not carry', (1025,)), ('more open than the room', (1024,)), ('opened', (1025,)), ('prices of the servers', (1050,)), ('the servers do not agree', (1048,)), ('more open than the limit', (1051,)), ('while a wish', (1042,)), ('the pool closes the seat', (1042,)), ('while a close is asked', (1042,)),
         ('below the margin of Core', (107, 108)), ('cannot pay', (107,)), ('cash below zero', (108,)), ('more contracts than the market allows', (114,)), ('the mark is too old', (106, 1050)), ('too far from the mark', (130,)), ('while traders hold', (1036,)),
         ('the pool may come', (1031,)), ('a move of a fifth', (1035,)), ('the pool holds more', (107, 1031, 1035)), ('took', (107, 108)))
DOOR = {'a wallet asks Core for a portfolio': 'MissingRequiredSignature', 'a second MakeDex': 'AccountAlreadyInitialized', "a wallet of an open dex trades with the pool": None, 'a wallet of an open dex takes a seat over': 'InvalidAccountData', 'a pool in an open dex': '1021'}
def code_ok(x, c):
    for w, cs in CODES:
        if w in str(x): return (int(c) if str(c).isdigit() else c) in cs
    return False
class Acc:
    __slots__ = ('cash', 'gain', 'n', 'side', 'k', 'rec')
    def __init__(s): s.cash = s.gain = s.n = s.k = 0; s.side = 0      # n units on side +1 long, -1 short
class Market:
    def __init__(s, st):
        s.c26 = st.get('head') not in (None, 'now', 'c23', 'c24', 'c25', 'elfs'); s.c26f = s.c26 and st.get('head') != 'c26'; s.c30 = s.c26f and st.get('head') != 'c26f'; s.c31 = s.c30 and st.get('head') != 'c30'; s.c32 = s.c31 and st.get('head') != 'c31'; s.first = {}
        T = {k: int(v) for k, v in st['terms'].items()}; s.T = T; s.mark = int(st['px0']); s.t = int(st['lastCrank']); s.K = {1: 0, -1: 0}; s.oi = {1: 0, -1: 0}; s.raw = {1: 0, -1: 0}
        s.a = {}; s.pot = s.owed = s.fee = s.buf = s.prem = 0; s.due = 0; s.loss = 0; s.lossM = s.mark; s.lossT = None; s.minDt = int(st['minFundDt']); s.fadeMost = 216_000 if st.get('head') in (None, 'now', 'c23', 'c24') else 78_840_000;      # the book forgets a tenth a day; until c24 at most one day a look (ECO-1)
        s.shares = {}; s.total = 0; s.lim = {}; s.vault = 0; s.status = 0; s.wal = []; s.low = 1 << 62; s.big = 0; s.dir = 0
        s.posts = {}; s.raw_ = s.lim_ = s.limT = s.pub = 0; s.bufSeen = s.badT = 0; s.staked = {}; s.why = {}
        s.spread = int(st['spread']); s.kink = int(st['kink']); s.util = int(st['util']); s.cap = int(st['cap']); s.split = [int(st['split'][k]) for k in ('protocol', 'buffer')]
        s.cap8 = (T['fundingCfg'] >> 32 & 0xffff) * 100; s.ceil = 200; s.ceilT = 0; s.thr = [int(x) for x in st['thr']]; s.lev = [200] + [int(x) for x in st['lev']]; s.wish = {}; s.heldFrom = None; s.stat = {}
        s.hor = max(0, T['maxStaleness'] - max(1, T['maxStaleness'] // 8, min(T['maxStaleness'] // 2, 300)))
        if T['fundingCfg'] & 0xffffffff or T['fundingCfg'] >> 48: raise Red('funding with a base rate, a dead band or a decay: not in the model')
    def acc(s, i):
        if i not in s.a: s.a[i] = Acc()
        return s.a[i]
    def add(s, k, v=1): s.stat[k] = s.stat.get(k, 0) + v
    # ---- positions
    def con(s, side, n, rnd=0):                        # contracts that n units of a side stand for
        if s.raw[side] <= s.oi[side]: return n
        return up(n * s.oi[side], s.raw[side]) if rnd else n * s.oi[side] // s.raw[side]
    def pos(s, i): x = s.acc(i); return s.con(x.side, x.n) if x.n else 0
    def signed(s, i): return s.pos(i) * s.acc(i).side
    def posUp(s, i): x = s.acc(i); return s.con(x.side, x.n, 1) if x.n else 0      # the rules that guard the pool count a cut position rounded up
    def lose(s, x):                                    # M3, first half; returns the debt that is left
        if not x.n: return 0
        d = s.K[x.side] - x.k; x.k = s.K[x.side]; won = x.n * d // (U * B) if d > 0 else 0; lost = up(x.n * -d, U * B) if d < 0 else 0
        x.gain += won; s.owed += won; g = min(lost, x.gain); x.gain -= g; s.owed -= g; lost -= g; c = min(lost, x.cash); x.cash -= c; s.pot += c; return lost - c
    def pay(s, *xs):                                   # M3, second half
        if s.status == 0 and s.owed <= s.pot:
            for x in xs: x.cash += x.gain; s.pot -= x.gain; s.owed -= x.gain; x.gain = 0
    def settle(s, i):
        x = s.acc(i)
        if s.lose(x): raise Red(f'account {i} was settled although it cannot pay')
        s.pay(x)
    def equity(s, i=0):                                # money after the loss since the last settlement; a gain that is not settled does not count
        x = s.acc(i); d = s.K[x.side] - x.k if x.n else 0
        if d >= 0: return x.cash
        return x.cash - min(x.cash, max(0, up(x.n * -d, U * B) - x.gain))
    def worth(s):                                      # c26f: with the gains that the market still owes the pool; only for closing winners and M16
        if not s.c26f: return s.equity()
        x = s.acc(0); d = (s.K[x.side] - x.k) * x.n if x.n else 0; return s.equity() + max(0, x.gain + (up(d, U * B) if d > 0 else 0) - (up(-d, U * B) if d < 0 else 0))
    def post(s, t, ts, ps):
        for i, q in ps:
            old = s.posts.get(i)
            if old and (t <= old[1] or ts < old[2]): continue
            s.posts[i] = (q, t, ts); f = [x for x in s.posts.values() if t - x[1] <= 75 and ts - x[2] <= 30]
            if len(f) < 2: continue
            m = sorted(x[0] for x in f)[(len(f) - 1) // 2]; ok = sorted((x[1] for x in f if abs(x[0] - m) * B <= 50 * m), reverse=True)
            if len(ok) < 2: continue
            s.raw_ = m; s.pub = max(s.pub, ok[1]); r = max(m, 10); was = s.lim_
            if was == 0: s.lim_ = r if r >= 10_000 else 0
            else: room = was * min(max(0, t - s.limT), 150) // 1500; s.lim_ = min(r, was + room) if r >= was else max(r, was - room)
            if not (s.lim_ == was and r != was): s.limT = t
    def now_price(s, t, asked=None):                   # what a close at the source's price reads (PoolOrders.lean pushNow, laterPush)
        if not s.raw_ or t - s.pub > 60: raise Red(f'a close at {t} on a price of {s.pub}')
        if asked is not None and not (asked + 15 <= s.pub and t <= asked + 150): raise Red(f'a wish of {asked} filled at {t} on a price of {s.pub}')
        return s.raw_
    # ---- M1, M2
    def crank(s, t):                                   # returns True if the mark moved or was confirmed, False if the crank was put off
        src, T, old, dt = s.lim_, s.T, s.mark, max(0, t - s.t)
        if s.status: return False
        if not src or t - s.pub > 150: raise Red(f'crank at {t} on a price of {s.pub}')
        empty = not (s.oi[1] or s.oi[-1] or s.raw[1] or s.raw[-1]); half = dt == 1 and T['maxMoveBps'] > 1 and not empty; full = old * T['maxMoveBps'] // B
        most = old * (T['maxMoveBps'] // 2) // B if dt == 1 and T['maxMoveBps'] > 1 else full
        if half and most == 0: return False
        c = old * s.cap8; dtc = min(dt, 720_000); d8 = c * dtc // DEN; hold = c * min(s.hor, 720_000) // DEN; capU = min(hold, 0x8000000 * B); dist = abs(src - old)
        rate = max(-s.cap8, min(s.cap8, s.prem)); was = 0 if empty else s.due; due = 0 if empty else was + old * rate * dtc      # > 0: longs owe shorts
        o = abs(due); side = 1 if due > 0 or (due == 0 and rate >= 0) else -1; oW = o // DEN; near5 = up(old * 5, B); lag = min(near5, most // 2)
        keep = 0 if dist > most + lag else min(up(d8, B), up(oW, B), most // 2, most + lag - dist); room = max(0, most - keep); far = dist >= (room if half else min(near5, room))
        if empty: new = src
        else: step = min(dist, room if keep else most); new = max(1, old + step if src >= old else old - step)
        mv = abs(new - old); rem = max(0, most - mv) * B; whole = min(oW, 0 if rem == 0 else d8, rem); oiP, rP, oiR, rR = s.oi[side], s.raw[side], s.oi[-side], s.raw[-side]
        if whole and (rP > oiP or rR > oiR):           # a side that was cut: only what both sides can book in whole units
            if rP > oiP and oiP: whole = (oiP * whole // rP) * rP // oiP
            if rR > oiR and oiR: whole = up(oiR * whole // rR * rR, oiR)
        n, extra = o, 0
        if whole and rP > oiP and oiP:                 # what the payers really book, rounded up, against what is due
            pays = (new < old) == (side == 1); b = mv * B
            if pays: q = up(oiP * (b + whole), rP) - up(oiP * b, rP)
            else: q = oiP * b // rP + up(oiP * (whole - b), rP) if b < whole else oiP * b // rP - oiP * (b - whole) // rP
            e = q * rP - whole * oiP
            if e >= rP: raise Red('payers book more than one unit too much')
            extra = up(e * DEN, oiP) if e >= 0 else -e * DEN // oiP; n = abs(o - extra) if e >= 0 else o + extra
        f = min(n // DEN, whole); kept = min(n // DEN - f, capU)
        # may the crank be put off, so that small amounts are not rounded away? (FeedRelay crankHoldsU, gateRefusesU)
        paid = 0 if (extra + (DEN if rR > oiR else 0)) // (DEN // 16) >= f else f; owed = max(0, oW - abs(was) // DEN); same = new == old; early = dt < s.hor
        fits = up(c * (dtc + 1 if dtc < 720_000 else dtc) // DEN, B) <= full // 2
        near = dist < near5 or (half and far and 2 * most < full and most < near5 and near5 + full < dist)
        off = (dt < s.minDt and same) or (early and same and paid == 0 and o != 0 and hold > 0) or (half and early and (min(d8, rem) < owed or far)) \
            or (early and not far and fits and d8 < 256 and hold > 0 and ((rem > 0 and d8 <= rem and d8 < owed) or (paid == 0 and oW != 0)))
        if dt == 0 or (near and off): return False
        s.t = t
        if empty: v = (src - old) * B; s.K[1] += v; s.K[-1] -= v; s.mark = src; s.due = 0; s.prem = 0; return True
        s.add('fundUp' if side > 0 else 'fundDown', f)
        if f and s.dir and s.dir != side: s.add('fundTurns')      # for the tables only: funding went through zero
        s.dir = side if f else s.dir; s.add('fundPaid', f * side); s.add('fundAbs', f); s.add('fundLost', n // DEN - f - kept); s.due = side * (kept * DEN + n % DEN)
        for z in (1, -1):
            v = z * (new - old) * B - z * side * f; r, c = s.raw[z], s.oi[z]
            s.K[z] += v if r == 0 or (v >= 0 and c >= r) else (c * v // r if v >= 0 else -up(c * -v, r))
        s.add('fundPool', -s.signed(0) * f * side); s.mark = new; s.low = min(s.low, s.equity()); s.big = max(s.big, s.pos(0) * new / U)      # for the tables only
        return True
    # ---- the book of the pool, M9
    def look(s, t):
        eq = s.equity(); q = s.posUp(0); up_ = s.mark - s.lossM; v = q * abs(up_); lost = (s.acc(0).side == 1) == (up_ < 0) if q else False
        dt = t - (s.lossT if s.lossT is not None else 0); s.loss = max(0, s.loss - (eq // 10) * min(dt, s.fadeMost) // 216_000)
        s.loss = s.loss + up(v, U) if lost else max(0, s.loss - v // U); s.lossM, s.lossT = s.mark, t
    def room(s): eq = s.equity(); return 2 * max(0, eq // 10 - s.loss) * U // s.mark
    def users(s, side): return max(0, s.oi[side] - (s.posUp(0) if s.acc(0).side == side else 0))
    def look1(s, t):                                   # before a fill: the book, and whether the buffer fell since the last fill
        if s.buf < s.bufSeen: s.badT = t
        s.bufSeen = s.buf; s.look(t)
    def risk(s):                                       # the pool's worst exposure W and L* (RiskController wOf, lpCovers); what was opened here = the users' units
        r = {z: s.con(z, s.raw[z] - (s.acc(0).n if s.acc(0).side == z else 0), 1) for z in (1, -1)}; m = s.posUp(0); lng = s.acc(0).side == 1
        a = m + r[1] if lng else max(0, r[1] - m); b = max(0, r[-1] - m) if lng else r[-1] + m; return max(a, b), max(a + r[1], b + r[-1])
    def young(s, t):
        if t > s.t + s.T['maxStaleness']: raise Red(f'the mark is too old: of {s.t}, now {t}')
    # ---- a fill of the trader i against the pool, M4 to M6
    def fill(s, i, buys, q, px, t, j=0):               # j: the other side, the pool unless two seats are closed against each other (M16)
        if q <= 0: raise Red(f'a fill of nothing at {t}')
        s.young(t)
        x, y = s.acc(i), s.acc(j); a, b = (x, y) if buys else (y, x); T = s.T
        if abs(px - s.mark) > s.mark * (T['imBps'] - T['mmBps']) // B and not (a.side == -1 and a.n and b.side == 1 and b.n and min(s.con(-1, a.n), s.con(1, b.n)) >= q): raise Red(f'price {px} too far from the mark {s.mark}')
        da, db = s.lose(a), s.lose(b)
        if da or db: raise Red(f'a side cannot pay at {t}')
        s.pay(a, b); hs = s.con(-1, a.n) if a.side == -1 else 0; hl = s.con(1, b.n) if b.side == 1 else 0
        cl = min(q, hs, hl); ov = min(q - cl, max(hs, hl) - cl); op = q - cl - ov; bt = cl < hl                       # both close, one hands over, both open
        chA, chB = op + (ov if bt else 0), op + (0 if bt else ov)
        new = []
        for z, off, held, on, taker, giver in ((1, q - chB, hl, chA, a, b), (-1, q - chA, hs, chB, b, a)):
            c, r = s.oi[z], s.raw[z]
            if on and r and not c: raise Red(f'units without a contract on side {z} at {t}')      # Core cannot add to it (until c30: until somebody sends op 13)
            add = on if not on or r == c else on * r // c
            had = giver.n if giver.side == z else 0; tk = had if off == held else up(off * r, c); s.oi[z] = c - off + on; s.raw[z] = r - tk + add; giver.n -= tk; new.append((taker, z, add))
        for taker, z, add in new:
            if add:
                if taker.n and taker.side != z: raise Red('a position on both sides')
                taker.side = z; taker.n += add
        for z in (a, b):
            z.k = s.K[z.side] if z.n else 0
            if not z.n: z.side = 0
        diff = up(q * abs(px - s.mark), U); p, g = (a, b) if px >= s.mark else (b, a); p.cash -= diff; g.cash += diff
        for z, ch in ((a, chA), (b, chB)): f = up(up(ch * s.mark, U) * T['tradeFeeBps'], B); z.cash -= f; s.fee += f; s.add('feePool' if z is y and not j else 'feeTraders', f)
        j or s.add('spread', diff if g is y else -diff); s.add('volume', q * s.mark // U)
        if ov + op:
            c = max(s.oi[1], s.oi[-1]); gap = min(abs(px - s.mark) * U // s.mark, T['maxMoveBps'] * 100); tg = gap if px >= s.mark else -gap; w = min((ov + op) * U // c, 250_000)
            s.prem += (tg - s.prem) * w // U if s.prem <= tg else -((s.prem - tg) * w // U)
        if a.cash < 0 or b.cash < 0: raise Red(f'cash below zero at {t}')
        if op and s.status: raise Red(f'an opening in a market that ends, at {t}')
        if op and max(s.oi.values()) > T['maxOi']: raise Red(f'more contracts than the market allows at {t}: {s.oi}')
        near = abs(px - s.mark) <= s.mark * (T['imBps'] - T['mmBps']) // B
        for z, ch, paid in ((a, chA, px >= s.mark), (b, chB, px <= s.mark)):      # C TradeFill Purse.check: who adds has the opening margin, who pays anything the lower one
            net = (diff if paid else -diff) + up(up(ch * s.mark, U) * T['tradeFeeBps'], B); held_ = s.con(z.side, z.n, 1) if z.n else 0
            bps = T['imBps'] if ch or (net > 0 and not near) else T['mmBps'] if net > 0 else None
            if bps and z.cash < s.need(z.side, held_, bps): raise Red(f'below the margin of Core after the fill at {t}: {z.cash} of {s.need(z.side, held_, bps)}')
        return op + ov
    def after(s, i, t, opened, was=None):              # the pool's own rules after a fill; leverage steps. was: (trader, pool) signed and W before it
        eq = s.equity(); tier = sum(eq >= x for x in s.thr); T = s.T
        cut = s.oi[1] < s.raw[1] or s.oi[-1] < s.raw[-1]; stress = 3 if s.status else 2 if cut else 1 if s.badT and t < s.badT + 12 else 0
        top = 200 if tier == 0 or stress >= 3 else min(max(200, min(s.lev[tier], 1 << 16 if not stress else s.lev[max(0, tier - stress)])), 500); x = s.acc(i)
        if opened:
            n = s.room(); us = s.users(x.side)
            if n <= 0 or us > n: raise Red(f'more open than the room at {t}: {us} of {n}')
            tb, lb, wb = was; ta, la = s.posUp(i) * x.side, s.posUp(0) * s.acc(0).side; same = ta * tb > 0
            mid = lb + tb - ta if tb and same and abs(ta) <= abs(tb) else lb + tb if tb and not same else lb; base = max(up(B * 100, min(s.ceil, top)), T['imBps'])
            if abs(la) > abs(mid) and us * B > s.kink * n: base = min(B, base + up((B - base) * (us * B - s.kink * n), n * (B - s.kink)))      # a crowded side: more margin
            if x.cash < s.need(x.side, abs(ta), base): raise Red(f'account {i} opened {abs(ta)} with {x.cash}, needs {s.need(x.side, abs(ta), base)} at {t}')
            if s.need(s.acc(0).side or 1, s.posUp(0), T['imBps']) > eq: raise Red(f'the pool holds more than its margin at {t}')
            w, l = s.risk(); rise = up(s.mark * 2000, B)
            if w > wb and w > n: raise Red(f'the pool may come to hold {w}, room {n}, at {t}')
            fee = up(up(w * (s.mark + rise), U) * T['tradeFeeBps'], B); req = max(up(up(w * (s.mark + rise), U) * T['imBps'], B) + (w - 1) // 2_000_000 + 1, T['minMm']) + fee + up(l * rise, U) if w else 0
            if req > eq: raise Red(f'the pool has {eq}, a move of a fifth needs {req}, at {t}')
        if top < s.ceil: s.ceil, s.ceilT = top, t
        elif top > s.ceil and s.ceilT + 12 <= t: s.ceil, s.ceilT = min(s.ceil + 100, top), t
    def order(s, e):                                   # M7, M8
        i, buys, t = e['who'], e['buys'], int(e['t']); qs = [int(x) for x in e['qs']]; q = int(e['ask']); s.look1(t); held = s.pos(i); x = s.acc(i); red = x.n and (x.side == 1) != buys; cap = min(s.cap, int(e['cap']))
        if i in s.wish and not (s.wish[i]['forced'] and e['ro']): raise Red(f'order of {i} at {t} while a wish of theirs is open')
        if (max(qs) - min(qs)) * B > min(qs) * 50: raise Red(f'the servers do not agree: {qs}')
        if e['ro']:
            if not red: raise Red(f'reduce-only order of {i} at {t} does not reduce')
            q = min(q, held)
        s.clearPool(t)
        ex = bool(red and q <= held); base = (max if buys else min)(qs + [s.mark]); was = (s.posUp(i) * x.side, s.posUp(0) * s.acc(0).side, s.risk()[0])
        if ex: px = base
        else:
            if any(abs(z - s.mark) > s.mark // 100 for z in qs): raise Red(f'prices of the servers {qs} at the mark {s.mark}')
            opens = max(0, q - s.posUp(i)) if red else q; n = min(s.room(), cap * U // s.mark); us = min(s.users(1 if buys else -1) + opens, n); over = us * B - s.kink * n
            uf = up(min(s.util, up(s.util * over, n * (B - s.kink))) * opens, q) if n and over > 0 else 0; fee = s.spread + uf
            px = up(base * (B + fee), B) if buys else base * (B - fee) // B
        s.fill(i, buys, q, px, t); s.after(i, t, not ex, was)
        if not ex and max(up(s.oi[z] * s.mark, U) for z in (1, -1)) > cap: raise Red(f'more open than the limit {cap} at {t}')
        if not x.n: s.wish.pop(i, None)
        return px, q, ex
    def settleWish(s, e):
        i, t = e['who'], int(e['t']); w = s.wish.pop(i, None)
        if not w: raise Red(f'no wish of {i} at {t}')
        src = s.now_price(t, w['t'])
        x = s.acc(i); held = s.pos(i); s.look1(t) if held else None; ours = s.pos(0) if x.n and s.acc(0).n and s.acc(0).side != x.side else 0; q = min(w['qty'], held)
        buys = x.side == -1; px = (max if buys else min)(s.mark, src); far_ = s.mark * (s.T['imBps'] - s.T['mmBps']) // B
        if w['forced']: q = s.withOwn(x, min(held, ours), min(w['qty'], held) if s.c31 else 0, ours, abs(px - s.mark) <= far_, t, not (w['worst'] and (px > w['worst'] if buys else px < w['worst'])))
        if not q: return False, 0, 0
        if s.c26 and w['forced']: px = min(px, s.mark + far_) if buys else max(px, s.mark - far_)
        bad = not w['forced'] and (px > w['worst'] if buys and w['worst'] else px < w['worst'] and not buys)
        if bad or (abs(px - s.mark) > s.mark * (s.T['imBps'] - s.T['mmBps']) // B and ours < q): return False, px, q
        s.fill(i, buys, q, px, t); s.after(i, t, False); return True, px, q
    def withOwn(s, x, part, own, ours, near, t, holds=True):        # M20: the pool's part, or all that the owner asked for
        if own <= part: return part
        after = max(0, own - ours) if ours else s.posUp(0) + own; most = up(up(own * (s.mark + s.mark * (s.T['imBps'] - s.T['mmBps']) // B), U) * s.T['tradeFeeBps'], B)
        if not near: s.note('ownFar', t); return part
        if not holds: s.note('ownPast', t); return part
        if s.need(x.side, after, s.T['imBps']) + most > s.equity(): s.note('ownHeavy', t); return part
        s.note('ownAll', t); return own
    def wishes(s, e, t):                                # an own wish, M20
        i, q, worst = e['who'], int(e['qty']), int(e['worst']); w = s.wish.get(i); ts = int(e['ts']) if 'ts' in e else None
        if q <= 0: raise Red(f'{i} asked for nothing at {t}')
        if w:
            if not w['forced']: raise Red(f'{i} asked for a close at {t} while a wish of theirs is open')
            if not s.c31 or q != ALL or worst or (w['qty'] == ALL and not (s.c32 and w['worst'])): raise Red(f'{i} asked for {q} at {t} although the pool closes the seat')
            s.note('widened', t); w['worst'] and w['qty'] == ALL and s.note('unlimited', t)
        s.wish[i] = dict(t=t, qty=q, worst=worst, forced=bool(w), ts=ts)
    def force(s, e):                                   # M10
        i, t = e['who'], int(e['t']); s.look(t); eq = s.worth(); x = s.acc(i)
        if s.c26 and s.status: raise Red(f'winner {i} closed at {t} in a market that ends')
        if not (eq // 5 < s.loss or eq // 2 < up(s.posUp(0) * s.mark, U)): raise Red(f'winner {i} closed at {t} although the pool is well: loss {s.loss} of {eq}')
        if not (x.n and s.acc(0).n and x.side != s.acc(0).side): raise Red(f'forced close of {i}, who holds nothing against the pool')
        if i in s.wish and s.wish[i]['forced'] and t <= s.wish[i]['t'] + 150: raise Red('forced twice')
        w = s.wish.get(i); own = w['qty'] if s.c31 and w and (s.c32 or not w['worst']) else 0; lim = w['worst'] if own else 0      # until c30 it wrote over the owner's own wish
        if w and not w['forced']: s.note('overOwn', t)
        if own and t <= w['t'] + 150: w['forced'] = True; s.note('kept', t)
        else: s.wish[i] = dict(t=t, qty=own, worst=lim, forced=True); own and s.note('keptLate', t)
        if lim: s.note('keptWorst', t)
    def need(s, side, q, bps): return 0 if not q else max(up(up(q * s.mark, U) * bps, B) + ((q - 1) // 2_000_000 + 1 if s.raw[side] > s.oi[side] else 0), s.T['minMm'])
    def isUnder(s, i, src):                            # M11, M17: q, money left, debt, under?, under only since c30?
        x = s.acc(i); T = s.T; d = (s.K[x.side] - x.k) * x.n; lost = up(-d, U * B) if d < 0 else 0; won = up(d, U * B) if d > 0 else 0; net = max(0, lost - x.gain - won); left = max(0, x.cash - net); debt = max(0, net - x.cash)
        qu = s.posUp(i); ahead = up(qu * max(0, (src - s.mark) * x.side), U); at = left + max(0, x.gain + won - lost)
        old = s.need(x.side, qu, T['mmBps'] + (T['imBps'] - T['mmBps']) // 4) > at + ahead - debt or (s.c26f and debt > 0); floor = s.c30 and max(0, at - debt) < s.need(x.side, qu, T['mmBps'])
        return left, debt, old or floor, floor and not old
    def note(s, k, t): s.add(k); s.first.setdefault(k, t)
    def underNo(s, e):                                 # op 22 closed nobody: then nobody whom it was sent for is under, or the pool cannot take the contracts
        t = int(e['t']); old = not s.raw_ or t - s.pub > 60
        if old != (e['code'] == 1052): raise Red(f'op 22 at {t} answered {e["code"]}, the price is of {s.pub}')      # no close on a price older than 60 slots
        if old: s.add('underOld'); return
        src = s.now_price(t)
        for i in e['seats']:
            x = s.acc(i); q = s.pos(i)
            if s.status or not q: continue
            left, debt, yes, _ = s.isUnder(i, src); ours = s.pos(0) if s.acc(0).n and s.acc(0).side != x.side else 0
            if yes and (debt or q <= ours): raise Red(f'seat {i} is under at {t} and could be closed, but op 22 was refused with {e["code"]}')
    def clearPool(s, t):                               # M18
        y = s.acc(0)
        if s.c30 and y.n and not s.pos(0):
            if y.k != s.K[y.side]: raise Red(f'the pool was cleared without a settlement at {t}')
            s.raw[y.side] -= y.n; y.n = y.side = 0; s.note('deadPool', t)
    def under(s, e):                                   # M11, M12
        t, res = int(e['t']), []; T = s.T; s.young(t); src = s.now_price(t)
        for i in e['seats']:
            x = s.acc(i); q = s.pos(i)
            if s.status or not q: continue
            left, debt, yes, new = s.isUnder(i, src)
            if not yes: continue
            if new: s.note('floor', t)
            if debt:
                s.look(t); short = s.lose(x); pays = min(short, s.buf); s.buf -= pays; s.pot += pays; s.add('badDebt', pays); z = x.side; s.oi[z] -= q; s.raw[z] -= x.n; o = -z
                far = lambda c, r: r != 0 if c == 0 else c * 1000 < r
                if s.buf == 0 or far(s.oi[z], s.raw[z]) or (s.oi[z] and far(s.oi[z], s.raw[o])): s.status = 1
                else: s.oi[o] -= q
                x.n = x.side = x.k = 0; s.wish.pop(i, None); res.append([i, 2, 0, q]); s.add('broke'); continue
            buys = x.side == -1; ours = s.pos(0) if s.acc(0).n and s.acc(0).side != x.side else 0; can = left
            if q > ours:
                most = up(up(q * (s.mark + s.mark * (T['imBps'] - T['mmBps']) // B), U) * T['tradeFeeBps'], B) if s.c26 else 0      # and Core's fee (c26)
                if s.need(s.acc(0).side or -1, s.posUp(0) + q, T['imBps']) + most > s.equity(): continue
                can = min(can, s.mark * (T['imBps'] - T['mmBps']) // B * q // U)
            s.look1(t); far_ = can * U // q; base = max(up(s.mark * (B + T['liqFeeBps']), B), src) if buys else min(s.mark * (B - T['liqFeeBps']) // B, src)
            px = max(1, base if abs(base - s.mark) < far_ else s.mark + (far_ if buys else -far_)); s.fill(i, buys, q, px, t); s.after(i, t, False); s.wish.pop(i, None); res.append([i, 1, px, q]); s.add('under')
        return res
    def over(s):                                       # M16 (c26, op 23): what the larger side of the users holds above half of the pool's money, in contracts
        most = s.worth() // 2 * U // s.mark; o = s.acc(0); held = lambda z: min(s.con(z, s.raw[z] - (o.n if o.side == z else 0)), max(0, s.oi[z] - (s.pos(0) if o.side == z else 0)))
        return max(0, held(1) - most, held(-1) - most)
    def two(s, e):                                     # a long seat against a short one: the source's price, at most 1 % from the mark, without the pool and its book
        a, b, t = e['long'], e['short'], int(e['t'])
        if not s.c26 or s.status: raise Red(f'two seats closed against each other at {t}: not in this program, or the market ends')
        x, y = s.acc(a), s.acc(b)
        if not (x.n and y.n and x.side == 1 and y.side == -1): raise Red(f'{a} and {b} are not a long and a short at {t}')
        q = min(s.over(), s.pos(a), s.pos(b)); src = s.now_price(t); gap = s.mark // 100
        if not q: raise Red(f'{a} and {b} closed at {t} although no side is over half of the pool')
        px = min(src, s.mark + gap) if src > s.mark else max(src, s.mark - gap); s.fill(b, True, q, px, t, a)
        for i in (a, b):
            if not s.acc(i).n: s.wish.pop(i, None)
        s.add('two'); return px, q
    def mayTake(s, i, a, t):                           # who may take money out (Core WithdrawCollateral, RiskController LpWithdraw, PoolOrders seat withdraw)
        x = s.acc(i); s.settle(i)
        if a <= 0: raise Red(f'{i} took nothing at {t}')
        if a > x.cash: raise Red(f'{i} took {a} of {x.cash} at {t}')
        if x.n and not s.status: s.young(t)
        if x.n and not s.pos(i) and x.cash - a < s.T['minMm']: raise Red(f'{i} took {a} of {x.cash} at {t}: cash below zero, units without a contract keep the least margin')
        if x.n and x.cash - a < s.need(x.side, s.posUp(i), s.T['imBps']): raise Red(f'{i} took {a} of {x.cash} at {t}, the margin is {s.need(x.side, s.posUp(i), s.T["imBps"])}')
        if i and x.n and s.c26f and x.cash - a < s.need(x.side, s.posUp(i), max(up(B * 100, s.ceil), s.T['imBps'])): raise Red(f'{i} took {a} of {x.cash} at {t}, what stays does not carry the position at {s.ceil / 100}x')
        if i == 0 and not s.status and any(x.n for j, x in s.a.items() if j): raise Red(f'the creator took {a} at {t} while traders hold positions')
        if i in s.wish: raise Red(f'{i} took {a} at {t} while a close is asked')
    def home(s):                                       # M15
        if s.owed == 0: s.fee += s.pot; s.pot = 0
def run(path):
    rows = [json.loads(l) for l in open(path)]
    if rows[0].get('v') != 3: s = Market.__new__(Market); s.stat = {}; s.money = dict(prot=0, cre=0); s.st = {}; s.path = []; s.seen = s.days = s.vault = s.low = s.big = 0; s.name = path.split('/')[-1]; return s, [f'{path}: an old journal: it does not hold the posts of the pushers']
    s = Market(rows[0]); bad = []; I = int; money = dict(into=0, out=0, prot=0, cre=0); st = {}; seen = 0; s.name = rows[0].get('scenario'); s.path = []
    def eq(what, t, mine, chain):
        nonlocal seen; seen += 1
        if mine != chain: bad.append(f'{what} at {t}: mine {mine}, chain {chain}')
    base = None; T0 = I(rows[0]['slot']); last = T0
    for e in rows[1:]:
        k = e['k']; t = I(e.get('t') or last)
        if t < last: bad.append(f'time runs back at {t}')
        last = t; s.now = t
        try:
            if k == 'dep': s.wal and e['who'] and s.wal.__setitem__(e['who'] - 1, s.wal[e['who'] - 1] - I(e['amt'])); s.acc(e['who']).cash += I(e['amt']); s.vault += I(e['amt']); money['into'] += I(e['amt'])
            elif k == 'names': s.wal = [I(x) for x in e['spare']]
            elif k == 'wd':
                x = s.acc(e['who']); a = I(e['amt']); s.mayTake(e['who'], a, t); x.cash -= a; s.vault -= a; money['out'] += a; s.wal and e['who'] and s.wal.__setitem__(e['who'] - 1, s.wal[e['who'] - 1] + a)
                if x.cash < 0: raise Red(f'{e["who"]} took out {a}, {-x.cash} more than there is')
            elif k == 'wdno':
                x = s.acc(e['who']); was = (x.cash, x.gain, x.k, s.pot, s.owed)      # a refused transaction leaves nothing behind, not even its settlement
                try: s.mayTake(e['who'], I(e['amt']), t); bad.append(f'{e["who"]} was refused {e["amt"]} at {t} ({e["code"]}) although it is free')
                except Red as x_: s.add('refusedOut'); code_ok(x_, e['code']) or bad.append(f'{e["who"]} was refused {e["amt"]} at {t} with {e["code"]}, the model says: {x_}')
                x.cash, x.gain, x.k, s.pot, s.owed = was
            elif k == 'mark' and base is None: base = (I(e['kl']), I(e['ks']))      # where the two indices start is arbitrary
            elif k == 'post': s.post(I(e.get('was', t)), I(e['ts']), [(i, I(q)) for i, q in e['p']])
            elif k == 'crank':
                kl, ks = I(e['kl']), I(e['ks']); eq("the feed's price and limited price", t, (s.raw_, s.lim_), (I(e['src']), I(e['lim']))); eq('did the crank count', t, s.crank(t), e['moved']); eq('mark', t, s.mark, I(e['m'])); eq('funding and price, longs', t, s.K[1], kl - base[0]); eq('funding and price, shorts', t, s.K[-1], ks - base[1])
            elif k == 'set': s.settle(e['who'])
            elif k == 'order': eq(f'order of {e["who"]} (price, contracts, exit)', t, s.order(e), (I(e['px']), I(e['qty']), bool(e['exit']))); s.add('orders'); s.add('openings', 0 if e['ro'] else 1)
            elif k == 'underno': s.underNo(e)
            elif k == 'dex':                           # M19: who has a portfolio in the market's dex
                eq('the dex is closed and has the address of the controller', t, (bool(e['closed']), bool(e['ours'])), (s.c30, s.c30)); eq('owners of the portfolios: pool and seats', t, e['owners'], ['pool'] + ['seat'] * (len(e['owners']) - 1)); eq('all in this dex', t, e['here'], len(e['owners']))
            elif k == 'door': eq(f'{e["what"]} (only pools and seats)', t, str(e['code']), DOOR[e['what']]); s.add('doors')
            elif k == 'orderno':                       # refused: the model must refuse it too
                z = copy.copy(s); z.a = {i: copy.copy(x) for i, x in s.a.items()}; z.oi = dict(s.oi); z.raw = dict(s.raw); z.wish = dict(s.wish); z.stat = {}; seen += 1
                try: z.settle(e['who']); z.settle(0); r = z.order(e); bad.append(f'order of {e["who"]} at {t} was refused ({e["code"]}) although it is allowed: {r}')
                except Red as x: s.add('refusedOrders'); code_ok(x, e['code']) or bad.append(f'order of {e["who"]} at {t} was refused with {e["code"]}, the model says: {x}'); why = ' '.join(w for w in str(x).split() if not any(c.isdigit() for c in w))[:60]; s.why[(e['code'], why)] = s.why.get((e['code'], why), 0) + 1
            elif k == 'wish':
                s.wishes(e, t)
            elif k == 'wishno':                        # refused: the model must refuse it too
                was, st_ = dict(s.wish), (dict(s.stat), dict(s.first)); seen += 1
                try: s.wishes(e, t); bad.append(f'a wish of {e["who"]} at {t} was refused ({e["code"]}) although it is allowed')
                except Red as x: code_ok(x, e['code']) or bad.append(f'a wish of {e["who"]} at {t} was refused with {e["code"]}, the model says: {x}')
                s.wish = was; s.stat, s.first = st_; s.add('refusedWishes')
            elif k == 'drop':
                w = s.wish.get(e['who'])
                if not w: raise Red(f'{e["who"]} called off a close at {t}, but none is open')
                if t <= w['t'] + (150 if w['forced'] else 49) or (not w['forced'] and w['ts'] is not None and I(e['ts']) <= w['ts'] + 20): raise Red(f'{e["who"]} called off a close of {w["t"]} at {t}')      # 20 s by the chain's clock; a journal without the clock: at least 50 slots
                s.wish.pop(e['who'], None)
            elif k == 'settle': m = s.settleWish(e); eq(f'asked close of {e["who"]}', t, m[0], e['done']); eq('source price at the close', t, s.raw_, I(e['src'])); eq(f'price of the asked close of {e["who"]}', t, m[1:], (I(e['px']), I(e['qty']))); s.add('wishes')
            elif k == 'force': s.force(e); s.add('forced')
            elif k == 'two': eq(f'{e["long"]} against {e["short"]} (price, contracts)', t, s.two(e), (I(e['px']), I(e['qty'])))
            elif k == 'calm': eq('nothing to close between two seats', t, s.over() > 0, False)
            elif k == 'under': eq('source price at the line', t, s.raw_, I(e['src'])); eq('seats under the line (who, how, price, contracts)', t, s.under(e), [[r[0], I(r[1]), I(r[2]), I(r[3])] for r in e['res']]); eq('buffer', t, s.buf, I(e['buf'])); eq('status', t, s.status, e['status'])
            elif k == 'stake':
                a = I(e['amt']); s.staked[e['who']] = t
                if s.status or (s.total == 0 and (s.buf or a <= 1000)): raise Red(f'{e["who"]} paid {a} into the buffer at {t}: not allowed, or not in the model')
                n = a - 1000 if s.total == 0 else a * s.total // s.buf; s.total += n + (1000 if s.total == 0 else 0); s.shares[e['who']] = s.shares.get(e['who'], 0) + n; s.buf += a; s.vault += a; money['into'] += a; st[e['who']] = [a, 0]
                if n <= 0: raise Red(f'{e["who"]} paid {a} into the buffer at {t} and got no share')
                eq(f'shares of {e["who"]}', t, s.shares[e['who']], I(e['shares'])); eq('buffer', t, s.buf, I(e['buf']))
            elif k == 'ask':
                if e['who'] in s.lim: raise Red(f'{e["who"]} asked for the buffer money twice, at {t}')
                s.lim[e['who']] = (s.shares[e['who']] * s.buf // s.total, t); eq('buffer', t, s.buf, I(e['buf']))
                if not s.lim[e['who']][0]: raise Red(f'{e["who"]} asked for nothing at {t}')
            elif k == 'unstake':
                w = e['who']; eq(f'shares of {w}', t, s.shares[w], I(e['shares'])); n = s.shares.pop(w); lim, t1 = s.lim.pop(w); g = min(n * s.buf // s.total, lim); s.total -= n; s.buf -= g; s.vault -= g; money['out'] += g; st[w][1] = g; eq(f'paid to {w} of the buffer', t, g, I(e['got'])); eq('buffer', t, s.buf, I(e['buf']))
                if t < max(t1 + 4500, s.staked[w] + 150): raise Red(f'{w} left the buffer too early: asked at {t1}, out at {t}')
            elif k == 'dist':
                a = s.fee; p, b = a * s.split[0] // B, a * s.split[1] // B; c = a - p - b
                if s.total < 20_000 or s.status > 1: p += b; b = 0
                if a == 0: raise Red('fees paid out twice')
                eq('fees paid out (all, protocol, creator, buffer)', t, (a, p, c, b), tuple(I(e[x]) for x in ('a', 'prot', 'cre', 'buf'))); s.fee = 0; s.buf += b; s.vault -= p + c; money['out'] += p + c; money['prot'] += p; money['cre'] += c; s.add('bufFees', b)
            elif k == 'wind':
                if s.status or t - s.t <= s.T['maxStaleness']: raise Red(f'the market was ended at {t}, its price is of {s.t}')
                s.status = 1
            elif k == 'clear':
                x = s.acc(e['who'])
                if not x.n: raise Red(f'{e["who"]} was cleared without a position at {t}')
                if x.n:
                    if s.status != 1 and s.pos(e['who']): raise Red(f'{e["who"]} was cleared in a living market')
                    if x.k != s.K[x.side]: raise Red(f'{e["who"]} closed without a settlement')
                    c = s.con(x.side, x.n); s.oi[x.side] -= c; s.raw[x.side] -= x.n; x.n = x.side = 0
            elif k == 'resolve':
                if s.status != 1 or any(s.oi.values()) or any(s.raw.values()): raise Red('the market was ended with open contracts')
                s.status = 2; s.num, s.den = min(s.pot, s.owed), s.owed; s.home()
            elif k == 'claim':
                x = s.acc(e['who'])
                if s.status != 2 or x.n: raise Red(f'{e["who"]} was paid out before the end')
                p = x.gain * s.num // s.den if s.den else 0; s.owed -= x.gain; x.gain = 0; x.cash += p; s.pot -= p; s.home()
            elif k == 'dead':                          # below zero after the market ended: as M12, but nobody else's contracts are cut any more
                x = s.acc(e['who']); q = s.pos(e['who']); n, z = x.n, x.side; short = s.lose(x)
                if s.status != 1 or not short: raise Red(f'{e["who"]} was closed below zero, but owes {short}, status {s.status}')
                pays = min(short, s.buf); s.buf -= pays; s.pot += pays; s.add('badDebt', pays); s.oi[z] -= q; s.raw[z] -= n; x.n = x.side = x.k = 0; s.add('broke')
            elif k == 'bal':
                D = U * B
                for i, (cap, unp, raw, pend, _) in enumerate(e['a']): x = s.acc(i); d = (s.K[x.side] - x.k) * x.n if x.n else 0; eq(f'account {i} (money, gains owed, units, not settled yet), {e["why"]}', t, (x.cash, x.gain, x.n * x.side, d // D if d >= 0 else -up(-d, D)), (I(cap), I(unp), I(raw), I(pend)))
                eq('pot, gains owed, insurance, buffer, fees', t, (s.pot, s.owed, 0, s.buf, s.fee), tuple(I(e[x]) for x in ('pot', 'owed', 'ins', 'buf', 'fee'))); eq('vault', t, s.vault, I(e['vault'])); eq('vault is the sum of its parts', t, s.vault, sum(x.cash for x in s.a.values()) + s.pot + s.buf + s.fee)
                eq('contracts and units (long, short)', t, [s.oi[1], s.oi[-1], s.raw[1], s.raw[-1]], [I(x) for x in e['oi']]); eq('premium', t, s.prem, I(e['prem']) - PREM if I(e['prem']) else 0); eq('loss book', t, s.loss, I(e['book'])); eq('leverage step', t, s.ceil, I(e['ceil'])); eq('status', t, s.status, e['status'])
                eq('protocol and creator have', t, (money['prot'], money['cre']), (I(e['prot']), I(e['cre'])))
                s.path.append((t, s.equity(), s.ceil, s.buf, s.signed(0) * s.mark / 1e12))
            elif k == 'end':
                eq('left in the vault', t, s.vault, I(e['vault'])); eq('money in = money out + rest', t, money['into'], money['out'] + s.vault); eq('protocol and creator', t, (money['prot'], money['cre']), (I(e['prot']), I(e['cre']))); eq('wallets of the traders', t, s.wal, [I(x) for x in e['wallets']])
                left = {i: x.cash + x.gain for i, x in s.a.items() if x.cash + x.gain}; eq('nobody is stuck', t, left, {}); s.end = e
        except (Red, KeyError, ZeroDivisionError) as x: bad.append(f'{k} at {t}: {type(x).__name__ if not isinstance(x, Red) else ""} {x}')
        if len(bad) > 40: break
    if rows[-1]['k'] != 'end': bad.append('the journal has no end')
    s.seen, s.money, s.st, s.days = seen, money, st, (last - T0) / 216_000; return s, bad
PREM = 1 << 62; ALL = (1 << 64) - 1
if __name__ == '__main__':
    fail = 0
    for p in sys.argv[1:]:
        s, bad = run(p); fail |= bool(bad); g = s.stat
        print(f"{str(getattr(s, 'name', p)):16s} {'RED' if bad else 'OK '} {getattr(s, 'days', 0):.1f} d, {getattr(s, 'seen', 0)} numbers compared, {g.get('openings', 0)} openings, volume ${g.get('volume', 0) / 1e6:,.0f}, broke {g.get('broke', 0)}, under {g.get('under', 0)}, forced {g.get('forced', 0)}, left {getattr(s, 'vault', 0)} atoms")
        for b in bad[:4]: print('    ', b[:330])
        if len(bad) > 4: print('     ...', len(bad), 'in all')
    sys.exit(fail)
