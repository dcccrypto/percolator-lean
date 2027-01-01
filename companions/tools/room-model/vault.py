"""A small model of the vault of a user's market, with the rules of percolator-lean rw/launch 9306a045, and the variants of match-exp-0101.

What is copied from the programs (PoolBook.lean, PoolOrders.lean, RiskController.lean, FeedRelay):
  size     a side of the market may be worth 2 x (a tenth of the pool's money - the loss in the book)         bookRoom, sideMost
  book     loss = position x move of the mark, a gain pays back and never counts ahead, a tenth fades in 216,000 slots   bookNext, fadeOf
  stop     loss > a fifth of what is left, or the pool's own position worth more than half of its money       pastStop
  wait     at the stop the mark does not move against the pool; the winners are closed (ops 21, 16)            markWaits
  two      what a side is worth above half of the pool's money is closed seat against seat (op 23)            sideOver
  under    a seat below 12.5 % margin is closed against the pool, half a per cent from the mark (op 22)        underBase
  price    an opening pays the spread and the crowd fee (0 up to half of the room, then up to 1 %) and 0.1 %; a close pays nothing
Money is settled at each step; gains are paid at once. The keeper is on time unless `late` says otherwise.
Variants: `room(side)` and `cost(side, qty)` are all that differs, see Rules.
"""
from dataclasses import dataclass, field

DAY = 216_000
STEP = 13 / 1500          # the mark's way in the 13 slots between two looks


@dataclass
class Rules:
    name: str = "A"
    spread: float = 0.01      # of an opening that makes the pool's net position larger
    spread_bal: float = None  # of an opening that makes it smaller (None: the same)
    net: bool = False         # room by net: a side may be worth the room plus what the other side is worth ...
    gross: float = 1.0        # ... but no more than so many times the room of today
    direct: float = None      # a crossed pair pays this each and does not ask the pool; None: no crossing
    direct_gross: float = 1.0 # a side with crossed pairs may be worth so many times the room of today (None: no limit)
    recall: bool = False      # when somebody leaves, what the pool would hold above today's room is closed on the other side, at the same mark
    refund: bool = False      # who is called back gets the spread back on that part, from the vault
    at_once: bool = False     # the call-back happens in the same transaction as the close that makes it due
    line: float = None        # from how many times the pool's money on a side seats are closed against each other (op 23; None: today's, 1, or 1/2 near the price)
    hold: float = 0.5         # the stop: the pool's own position is worth more than this part of its money
    recall_wait: bool = True  # the mark does not go against the vault while such a close is due
    fee: float = 0.001
    crowd_max: float = 0.01
    kink: float = 0.5


@dataclass
class Seat:
    who: int
    q: float = 0.0            # contracts, long above 0
    cash: float = 0.0         # settled money, may go below 0 only in a jump
    paid: float = 0.0         # spread and fees


@dataclass
class Vault:
    r: Rules
    E: float = 50_000.0
    P: float = 1.0
    src: float = None
    loss: float = 0.0
    slot: int = 0
    seats: list = field(default_factory=list)
    spread_in: float = 0.0
    fees_in: float = 0.0
    buffer_paid: float = 0.0
    n21: int = 0
    n23: int = 0
    n22: int = 0
    nrec: int = 0
    recalled: float = 0.0
    due: float = 0.0          # contracts to call back
    low: float = None

    def __post_init__(self):
        self.src = self.P
        self.E0 = self.E
        self.low = self.E

    # ---- what stands
    def side(self, s):
        return sum(x.q * s for x in self.seats if x.q * s > 0)

    def pos(self):
        return -sum(x.q for x in self.seats)

    def room0(self):
        """today's room of a side, in money"""
        most = self.E / 10
        return 0.0 if most < self.loss else 2 * (most - self.loss)

    def room(self, s, direct=False):
        """how much more (money) may be opened on side s"""
        n = self.room0()
        mine, other = self.side(s) * self.P, self.side(-s) * self.P
        r = self.r
        if direct:
            return float("inf") if r.direct_gross is None else max(0.0, n * r.direct_gross - mine)
        top = min(n + other, n * r.gross) if r.net else n
        if n <= 0:
            top = 0
        return max(0.0, top - mine)

    def past_stop(self):
        return self.E / 5 < self.loss or abs(self.pos()) * self.P > self.E * self.r.hold * (1 + 1e-9)

    # ---- trades
    def cost(self, s, q):
        """spread and crowd fee of an opening of q contracts on side s, as a fraction of the whole"""
        r, n = self.r, self.room0()
        pos = self.pos()
        bal = min(q, max(0.0, pos * s))            # a long is balancing while the pool is long
        sb = r.spread if r.spread_bal is None else r.spread_bal
        sp = (sb * bal + r.spread * (q - bal)) / q
        users = (self.side(s) + q) * self.P
        if r.net:
            users = max(0.0, users - self.side(-s) * self.P)
        u = users / n if n > 0 else 1
        crowd = 0.0 if u <= r.kink else min(1.0, (u - r.kink) / (1 - r.kink)) * r.crowd_max
        return sp + crowd

    def open(self, x, s, money):
        """opens up to `money` of value on side s for seat x against the pool; returns the money that was opened"""
        if abs(self.src / self.P - 1) > 0.01:
            return 0.0
        money = min(money, self.room(s) * (1 - 1e-9))
        if money <= 1e-9:
            return 0.0
        q = money / self.P
        c = self.cost(s, q) * money
        pos = self.pos()
        hand = min(q, max(0.0, pos * s))           # contracts that the pool hands over: it pays no Core fee for them
        pf = self.r.fee * (q - hand) * self.P
        x.q += s * q
        x.cash -= c + self.r.fee * money
        if self.due:                                # an opening that made the pool's position smaller, or turned it, took so much of the call-back away
            self.due = 0.0 if self.pos() * pos <= 0 else max(0.0, self.due - max(0.0, abs(pos) - abs(self.pos())))
        x.paid += c + self.r.fee * money
        self.E += c - pf
        self.spread_in += c - pf
        self.fees_in += self.r.fee * money + pf
        return money

    def cross(self, a, b, money):
        """a buys and b sells to each other, both opening, without the pool"""
        r = self.r
        money = min(money, self.room(1, True), self.room(-1, True))
        if money <= 1e-9:
            return 0.0
        q = money / self.P
        for x, s in ((a, 1), (b, -1)):
            x.q += s * q
            x.cash -= (r.direct + r.fee) * money
            x.paid += (r.direct + r.fee) * money
        self.E += 2 * r.direct * money
        self.spread_in += 2 * r.direct * money
        self.fees_in += 2 * r.fee * money
        return money

    def close(self, x, q=None, off=0.0):
        """seat x closes q contracts against the pool at the mark (off: so far from it, against the seat)"""
        have = abs(x.q)
        q = have if q is None else min(q, have)
        if q <= 0:
            return 0.0
        # what the pool has to take over needs its opening margin (20 %)
        s = 1 if x.q > 0 else -1
        before = abs(self.pos())
        after = self.pos() + s * q
        if abs(after) > abs(self.pos()):
            most = self.E / 0.2 / self.P
            if abs(after) > most:
                q = max(0.0, q - (abs(after) - most))
        x.q -= s * q
        x.cash -= off * q * self.P
        self.E += off * q * self.P
        now = abs(self.pos())
        if self.r.recall:
            self.due = max(self.due, now - max(before - self.due, self.room0() / self.P)) if now > before else max(0.0, self.due - (before - now))   # in parts: what is due already is not what it 'held before'
            if self.due and self.r.at_once:
                self.recall()
        return q

    # ---- time
    def move(self, to, slots=13, step=STEP, keeper=True):
        """one look: the mark goes one step towards `to` unless it waits. The source is at `to`, at most 8 % ahead (as in the scenes)."""
        self.slot += slots
        fade = self.E / 10 * slots / DAY
        self.src = min(to, self.P * 1.08) if to > self.P else max(to, self.P * 0.92)
        new = min(to, self.P * (1 + step)) if to > self.P else max(to, self.P * (1 - step))
        d = new - self.P
        pos = self.pos()
        wait = (self.past_stop() or (self.due * self.P > 1e-6 and self.r.recall_wait)) and pos * d < 0
        if wait:
            d = 0.0
        self.P += d
        for x in self.seats:
            x.cash += x.q * d
        self.E += pos * d
        v = pos * d
        self.loss = max(0.0, self.loss - fade)
        self.loss = self.loss - v if v < 0 else max(0.0, self.loss - v)
        self.low = min(self.low, self.E)
        if keeper:
            self.keeper()
        return not wait

    def keeper(self):
        if self.due:
            self.recall()
        # op 23 first
        for _ in range(4 * len(self.seats) + 4):
            share = 2 if abs(self.src / self.P - 1) <= 0.01 else 1
            over = max(self.side(1), self.side(-1)) * self.P - (self.E / share if self.r.line is None else self.E * self.r.line)
            if over <= 1e-6:
                break
            a = max(self.seats, key=lambda x: x.q)
            b = min(self.seats, key=lambda x: x.q)
            if a.q <= 0 or b.q >= 0:
                break
            q = min(a.q, -b.q, over / self.P)
            a.q -= q
            b.q += q
            self.n23 += 1
        # ops 21 and 16: all winners are marked, each closes as far as the pool holds the other side
        if self.past_stop():
            for x in self.seats:
                p = self.pos()
                if x.q * p < 0:
                    q = min(abs(x.q), abs(p))
                    x.q -= q if x.q > 0 else -q
                    self.n21 += 1
        # op 22
        for x in self.seats:
            if x.q and x.cash < 0.125 * abs(x.q) * self.P:
                if x.cash <= 0:
                    self.buffer_paid -= x.cash
                    x.cash = 0.0
                v = abs(x.q) * self.P
                off = min(0.005, x.cash / v)
                self.close(x, off=off)
                self.n22 += 1

    def recall(self):
        """E: a close made the vault's position larger than the room of today (what it held before that close is left alone). What is above goes at the mark, from the
        seats on the other side, the last to open first: their extra room was lent by the one who left."""
        pos, over = self.pos(), self.due
        self.due = 0.0
        for x in reversed(self.seats):
            if x.q * pos < 0 and over * self.P > 1e-6:
                t = min(abs(x.q), over)
                x.q -= t if x.q > 0 else -t
                over -= t
                self.nrec += 1
                self.recalled += t * self.P
                if self.r.refund:
                    b = self.r.spread * t * self.P
                    x.cash += b; x.paid -= b; self.E -= b; self.spread_in -= b
