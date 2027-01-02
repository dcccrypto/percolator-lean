#!/usr/bin/env python3
"""Mend the proofs that a change of a program broke. No model, no network: small edits of the old proof, Lean judges each.

  python3 -B scripts/mend.py [--left FILE] [MODULE ...]

Change the program, then run this, for example on the modules that the gate names. It builds them, and where a theorem under
Proofs/ fails it looks for a small edit of its old proof that holds: names and numbers that the change renamed, a premise, a
field or an argument more or less, facts that changed places. It writes the edit into the file, builds on, and ends with your
gate's `lake build --wfail`. `git diff` shows all it did.

It learns from the change of the program and from proofs that are repaired already. Repair one by hand, run it again, and it
tries the same on the others. --left FILE: the theorems it could not mend, each with its old proof, the error, the goal and the
best edit so far, as tasks for lean-svm/scripts/lean_prover.py.

It edits proofs. A statement under Proofs/ changes only where a name of the program is gone, to its new name, and the list shows
it. Any other new statement is only proposed. It never touches a definition, an Audit page or an Impl file.
"""

import argparse
import collections
import concurrent.futures
import difflib
import heapq
import json
import os
import queue
import re
import subprocess
import sys
import threading
import time


TOKEN = re.compile(
    r"\s+|--[^\n]*|:=|=>|<;>|<\|>|\|>\.|\|>|<\||&&|\|\||==|!=|<=|>=|\.\."
    r"|[^\W\d][\w'!?\u2080-\u2089]*(?:\.[\w'!?\u2080-\u2089]+)*"
    r"|\.(?:\d+)(?:\.\d+)*(?![\w])|\d+|[^\w\s]|\w+"
)
DECLARATION = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma|def|abbrev)\s+([^\s:({\[]+)",
    re.M,
)
OPEN = {"⟨": "⟩", "(": ")", "[": "]", "{": "}"}
CLOSE = {close: opening for opening, close in OPEN.items()}
# stands in a template for "any one name"
WILD = "\x00"

# where one side of an operator ends; for `∨` and `∧` an `=` is still part of the side
OPERAND_STOPS = frozenset("⟨ ⟩ ( ) [ ] { } , ; := => ↔ → : || && ∨ ∧ <;> = by fun have exact show ·".split())
# words that are not names, when two names may change places
NOT_SWAPPED = frozenset("by at with fun from exact have refine trivial".split())
# words that are not names, when a function may take one thing more
NOT_ARGUMENTS = frozenset(
    "by at with fun from exact have refine rw simp only intro obtain show apply cases if then else let rintro rfl "
    "omega decide".split()
)
# words in front of which no new name is put
NOT_BEFORE_NAME = frozenset("by at with fun from".split())
# words in front of which no `_` is put
NOT_BEFORE_HOLE = frozenset(("by", "at", "with", ":=", "=>"))
# words that are never deleted alone
NOT_DELETED = frozenset("by at with exact rw simp refine obtain have fun".split())

# tactics that may finish a step alone
LEAF = re.split(
    r"\s*;;\s*",
    """omega ;; assumption ;; simp_all ;; grind ;; rfl ;; decide ;; (intros; simp_all; done) ;;
(constructor <;> assumption)""",
)


# proofs that may replace `Iff.rfl` when the facts stand in another order
REORDER_PROOFS = re.split(
    r"\s*;;\s*",
    """(by simp only [and_comm, and_left_comm, and_assoc]) ;; (by constructor <;> (intro h; simp_all)) ;; (by grind) ;;
(by constructor <;> (intro h; grind))""",
)
# other forms of a pair of facts {e} that Lean says does not fit
PAIR_WRAPPERS = re.split(
    r"\s*;;\s*",
    """⟨({e}).2, ({e}).1⟩ ;; (by have := {e}; simp_all) ;; (by have := {e}; grind) ;;
(by have := {e}; simpa [and_comm, and_left_comm, and_assoc, Bool.or_comm, Bool.and_comm] using this)""",
)
# other forms of an argument {e} that Lean names; {q} is the same in brackets when it has more than one word
ARGUMENT_WRAPPERS = re.split(
    r"\s*;;\s*",
    """{q}.1 ;; {q}.2 ;; {q}.2.1 ;; {q}.2.2 ;; (fun _ => {e}) ;; (fun _ _ => {e}) ;; ({q} _) ;; ({q} _ _) ;;
{q}.symm ;; {q}.mp ;; {q}.mpr ;; (.inl {q}) ;; (.inr {q}) ;; ⟨_, {e}⟩ ;; ⟨{e}, _⟩ ;; (.of_eq {q}) ;;
(by simpa using {e}) ;; (by simp_all) ;; (by omega) ;; (by assumption) ;; (by grind) ;; (by exact?) ;;
(by first | exact {e} | (apply {q} <;> assumption))""",
)

ARGUMENT_MISMATCH = r"The argument\n\s+([\s\S]*?)\nhas type"


def tokenize(text):
    """Cut Lean text into tokens; spaces and comments are tokens too, so joining them gives the text back."""
    return TOKEN.findall(text)


def is_word(token):
    """Is this token more than space or a comment?"""
    return not token.isspace() and not token.startswith("--")


def words(text):
    """The tokens of a text without spaces and comments."""
    return [token for token in tokenize(text) if is_word(token)]


def real_positions(tokens):
    """The places in `tokens` that are not space or comment."""
    return [i for i, token in enumerate(tokens) if is_word(token)]


def closing_bracket(tokens, start):
    """The place of the bracket that closes the one at `start`, or None."""
    depth = 0
    for close in range(start, len(tokens)):
        if tokens[close] in OPEN:
            depth += 1
        elif tokens[close] in CLOSE:
            depth -= 1
            if depth == 0:
                return close
    return None


def commas(tokens, start, end):
    """The commas between two brackets that are not inside inner brackets."""
    depth = 0
    found = []
    for pos in range(start + 1, end):
        if tokens[pos] in OPEN:
            depth += 1
        elif tokens[pos] in CLOSE:
            depth -= 1
        elif tokens[pos] == "," and depth == 0:
            found.append(pos)
    return found


def is_name(token):
    """Is this token a Lean name?"""
    return bool(re.match(r"^[^\W\d][\w'.!?]*$", token))


def names_near(line_words, first, last):
    """The heads of the names (`x` of `x.y`) from word `first` to a little behind word `last`."""
    return {word.split(".")[0] for word in line_words[first : last + 12] if re.match(r"[^\W\d]", word)}


def operands(line_words, pos):
    """The two sides of the operator at `k`: where the left one starts and where the right one ends."""
    stops = OPERAND_STOPS - {"="} if line_words[pos] in ("∨", "∧") else OPERAND_STOPS
    start = pos - 1
    depth = 0
    while start >= 0:
        if line_words[start] in CLOSE:
            depth += 1
        elif line_words[start] in OPEN:
            if depth == 0:
                break
            depth -= 1
        elif depth == 0 and line_words[start] in stops:
            break
        start -= 1
    end = pos + 1
    depth = 0
    while end < len(line_words):
        if line_words[end] in OPEN:
            depth += 1
        elif line_words[end] in CLOSE:
            if depth == 0:
                break
            depth -= 1
        elif depth == 0 and line_words[end] in stops:
            break
        end += 1
    return start + 1, end


def fold(line):
    """Break a line over 120 columns at a space, the rest two columns further in."""
    parts = []
    deeper = re.match(r"[ ·]*", line).group(0).replace("·", " ") + "  "
    while len(line) > 120 and line.rfind(" ", len(deeper), 120) > len(deeper):
        at = line.rfind(" ", len(deeper), 120)
        parts.append(line[:at].rstrip())
        line = deeper + line[at:].lstrip()
    return parts + [line]


def spaced(new_words):
    """Turn words into tokens, with spaces where Lean text usually has them."""
    tokens = []
    for word in new_words:
        if tokens and not (word in ",)]}⟩" or tokens[-1] in "([{⟨" or word.startswith(".") and not word == "."):
            tokens.append(" ")
        tokens.append(word)
    return tokens


def splice(tokens, positions, at, count, new_words):
    """Put `new_words` in place of `count` words from word `at` on; with `count` 0 they are inserted before it."""
    if count:
        return tokens[: positions[at]] + spaced(new_words) + tokens[positions[at + count - 1] + 1 :]
    if at < len(positions):
        return tokens[: positions[at]] + spaced(new_words) + [" "] + tokens[positions[at] :]
    return tokens + [" "] + spaced(new_words)


def swap_parts(tokens, positions, left, middle, right):
    """Exchange the two parts of a tuple or list that stand between the words `left`, `middle` and `right`."""
    return (
        tokens[: positions[left] + 1]
        + tokens[positions[middle] + 1 : positions[right]]
        + [",", " "]
        + tokens[positions[left] + 1 : positions[middle]]
        + tokens[positions[right] :]
    )


def swap_tokens(tokens, positions, one, other):
    """A copy of `tokens` in which the words `one` and `other` have changed places."""
    swapped = list(tokens)
    i1, i2 = positions[one], positions[other]
    swapped[i1], swapped[i2] = swapped[i2], swapped[i1]
    return swapped


def without_part(tokens, positions, marks, q):
    """Drop part `q` of a bracket with its comma; `marks` are the opening bracket, the commas and the closing one."""
    if q < len(marks) - 2:
        return tokens[: positions[marks[q] + 1]] + tokens[positions[marks[q + 1] + 1] :]
    return tokens[: positions[marks[q]]] + tokens[positions[marks[q + 1]] :]


def templates(old_text, new_text):
    """What a change of the program teaches beyond its exact words: [W == F] became [g W] for any W."""
    old, new = words(old_text), words(new_text)
    opcodes = difflib.SequenceMatcher(None, old, new, autojunk=False).get_opcodes()
    found = collections.Counter()
    for q in range(len(opcodes) - 2):
        head, middle, tail = opcodes[q : q + 3]
        if head[0] == "equal" or middle[0] != "equal" or tail[0] == "equal":
            continue
        if middle[2] - middle[1] != 1 or not is_name(old[middle[1]]):
            continue
        left = old[head[1] : head[2]] + [WILD] + old[tail[1] : tail[2]]
        right = new[head[3] : head[4]] + [WILD] + new[tail[3] : tail[4]]
        if 1 < len(left) <= 8 and len(right) <= 8 and any(is_name(v) for v in left):
            found[(tuple(left), tuple(right))] += 1
    return found


def renamed_fields(pool):
    """x.old became x.new somewhere: the field has a new name, whatever stands before it"""
    found = collections.Counter()
    for _, old, new, _ in pool:
        if len(old) == 1 and len(new) == 1 and is_name(old[0]) and is_name(new[0]) and old != new:
            x, y = old[0].split("."), new[0].split(".")
            if len(x) == len(y) and sum(u != v for u, v in zip(x, y)) == 1:
                u, v = next((u, v) for u, v in zip(x, y) if u != v)
                if len(u) > 2 and not u.isdigit():
                    found[(u, v)] += 1
    return [pair for pair, _ in found.most_common(20)]


def commute(tokens):
    """`simp only [.. or_eq_true ..]` also gets the law that swaps the sides"""
    text = "".join(tokens)
    text = re.sub(r"\[((?:[^\[\]])*or_eq_true)", r"[or_comm, \1", text)
    return tokenize(re.sub(r"\[((?:[^\[\]])*and_eq_true)", r"[and_comm, \1", text))


def rename_part(tokens, rename, bare):
    """Give a field its new name inside the names; with `bare` also where it stands alone or first."""
    old, new = rename
    renamed = []
    for token in tokens:
        if is_name(token) and ("." in token or bare):
            pieces = token.split(".")
            token = ".".join([new if piece == old and (i or bare) else piece for i, piece in enumerate(pieces)])
        renamed.append(token)
    return renamed


def apply_template(tokens, left, right):
    """Rewrite every place that fits the template `left` into `right`."""
    i = 0
    while True:
        positions = real_positions(tokens)
        line_words = [tokens[p] for p in positions]
        hit = next(
            (
                pos
                for pos in range(i, len(line_words) - len(left) + 1)
                if all(
                    x == WILD and is_name(line_words[pos + q]) or x == line_words[pos + q] for q, x in enumerate(left)
                )
            ),
            None,
        )
        if hit is None:
            return tokens
        name = line_words[hit + left.index(WILD)]
        new_words = [name if x == WILD else x for x in right]
        tokens = tokens[: positions[hit]] + spaced(new_words) + tokens[positions[hit + len(left) - 1] + 1 :]
        i = hit + len(right)


class Step:
    """One failed proof text and where its first error is: what all kinds of edits share. Words are counted from 0."""

    def __init__(self, tokens, errs):
        """Find the words, the words of the error and the line where the error starts."""
        self.tokens = tokens
        self.text = "".join(tokens)
        encoded = self.text.encode()
        self.char_from = len(encoded[: max(0, errs[0]["a"])].decode(errors="ignore"))
        self.char_to = len(encoded[: max(0, errs[0]["b"])].decode(errors="ignore"))
        self.message = errs[0]["m"]
        self.positions = real_positions(tokens)
        self.words = [tokens[i] for i in self.positions]
        if not self.positions:
            return
        offsets = []
        offset = 0
        for token in tokens:
            offsets.append(offset)
            offset += len(token)
        # the first and the last word of the error
        self.first = next(
            (pos for pos, i in enumerate(self.positions) if offsets[i] + len(tokens[i]) > self.char_from),
            len(self.positions) - 1,
        )
        self.last = max(
            self.first,
            max((pos for pos, i in enumerate(self.positions) if offsets[i] < self.char_to), default=self.first),
        )
        self.line_start = self.text.rfind("\n", 0, self.char_from) + 1
        end = self.text.find("\n", max(self.char_from, self.char_to - 1))
        self.line_end = len(self.text) if end < 0 else end
        self.indent = re.match(r"[ ·]*", self.text[self.line_start :]).group(0)
        # the first word of the line of the error
        self.start = next((pos for pos, i in enumerate(self.positions) if offsets[i] >= self.line_start), self.first)
        self.start = min(self.start, self.first)
        # the words around the error, the closest first
        around = range(max(0, self.start - 2), min(len(self.words), max(self.last, self.first) + 25))
        self.near = sorted(around, key=lambda pos: abs(pos - self.first))

    def splice(self, pos, count, new_words):
        """The proof with `count` words from word `k` on replaced by `new_words`."""
        return splice(self.tokens, self.positions, pos, count, new_words)

    def replace(self, first, last, new_tokens):
        """The proof with the words `first` to `last` replaced by these tokens, no spaces added."""
        return self.tokens[: self.positions[first]] + new_tokens + self.tokens[self.positions[last] + 1 :]

    def source(self, first, last):
        """The text from word `first` to word `last`, as it is written."""
        return "".join(self.tokens[self.positions[first] : self.positions[last] + 1])

    def delete(self, pos):
        """The proof without word `k`."""
        return self.tokens[: self.positions[pos]] + self.tokens[self.positions[pos] + 1 :]

    def hits(self, wanted):
        """Up to two places near the error where the words `wanted` stand, the closest first."""
        around = range(max(0, self.start - 4), min(len(self.words), self.last + 40))
        found = [pos for pos in around if self.words[pos : pos + len(wanted)] == wanted]
        found.sort(key=lambda pos: abs(pos - self.first))
        return found[:2]

    def names_near(self):
        """The heads of the names in this step."""
        return names_near(self.words, self.start, self.last)

    def pattern_words(self):
        """The names in this step, whole and their heads."""
        window = [x for x in self.words[self.start : self.last + 12] if re.match(r"[^\W\d]", x)]
        return set(window) | {x.split(".")[0] for x in window}


# two neighbours in a tuple: the three words around them are `left`, `middle`, `right`; the other fields give the order
Pair = collections.namedtuple("Pair", "cold unrelated distance number left middle right")


class Mender:
    """The search for one theorem: makes edits of its old proof and lets Lean judge each."""

    def __init__(self, ask, pool, budget, tryms, fresh=(), names=(), defs=(), tpl=(), gone=None):
        """`ask` sends a text to Lean, `pool` are the edits the change teaches, `budget` is seconds for this theorem.
        `gone`: names that the change replaced, each with its one new name."""
        self.gone = dict(gone or {})
        self.changed = None
        self.forced = True
        self.filled = {}
        self.tpl = [(list(left), list(right)) for left, right in tpl][:40]
        self.names = list(names)
        self.defs = list(defs)
        self.tag = None
        self.pairs = []
        self.best = None
        self.fresh = list(fresh)
        self.ask = ask
        self.pool = pool
        self.t0 = time.time()
        self.budget = budget
        self.ms = tryms
        self.n = 0
        self.seen = {}

    def learned(self, tokens):
        """the change of the program, carried over to these words: everything at once, then one by one"""
        renames = renamed_fields(self.pool)
        found = []
        base = self.apply_all(tokens, 1)
        for start in (tokens, base):
            for bare in (0, 1):
                renamed = start
                for rename in renames:
                    renamed = rename_part(renamed, rename, bare)
                found.append(renamed)
                templated = renamed
                for left, right in self.tpl:
                    templated = apply_template(templated, left, right)
                found.append(templated)
        for left, right in self.tpl:
            found.append(apply_template(tokens, left, right))
        for rename in renames:
            found += [rename_part(tokens, rename, 0), rename_part(tokens, rename, 1)]
        return [x for x in found if x != tokens]

    def left(self):
        """Seconds that are left for this theorem."""
        return self.budget - (time.time() - self.t0)

    def fill(self, text, reply):
        """`exact?` is a search, not a proof: put in what it found, and see if that holds."""
        for hint in reply.get("hints", []):
            hint = re.sub(r"^[\s\S]*?Try this:\s*(?:\[\w+\]\s*)?", "", hint).strip()
            text = text.replace("exact?", re.sub(r"\s*\n\s*", " ", hint), 1)
        # an alternative that was never reached
        text = text.replace(" | exact?", "")
        self.n += 1
        return text if "exact?" not in text and self.ask(text, 30000)["ok"] else None

    def judge(self, tokens, better=None):
        """Ask Lean about this proof and grade the answer; None if it was asked before."""
        outcome = self.first_judge(tokens, better)
        text = "".join(tokens)
        if outcome and outcome[3]["ok"] and "exact?" in text:
            self.filled[text] = self.fill(text, outcome[3])
            if self.filled[text] is None:
                return (10**6, 9, [dict(a=0, b=0, m="exact?")], dict(outcome[3], ok=False))
        return outcome

    def first_judge(self, tokens, better):
        """Ask Lean about this proof, or None if asked before; `better` says if an outcome is progress."""
        text = "".join(tokens)
        if text in self.seen:
            return None
        self.n += 1
        self.seen[text] = 1

        def time_limit():
            """Milliseconds that Lean may use for this question."""
            return int(max(1000, min(self.ms, self.left() * 1000)))

        # a proof that is no progress may stop early; only a full run can confirm progress
        if better:
            outcome = self.grade(text, self.ask(text, time_limit(), stop=True))
            if outcome[3]["ok"] or not better(outcome):
                return outcome
        return self.grade(text, self.ask(text, time_limit()))

    def grade(self, text, reply):
        """(words behind the first error, number of errors, errors, reply): smaller is better."""
        if reply["ok"]:
            return (0, 0, [], reply)
        errs = reply["errs"] or [dict(a=0, b=0, m="cut")]
        if reply.get("cut"):
            return (10**6, 9, errs, reply)
        encoded = text.encode()
        rest = len(words(encoded[max(errs[0]["a"], 0) :].decode(errors="ignore")))
        if reply.get("parse"):
            rest += 10**5
        return (rest, len(errs), errs, reply)

    def apply_all(self, tokens, context):
        """Make every known edit wherever it fits; `context` is how many words around it must also fit."""
        for before, old, new, after in self.pool:
            if not old and context == 0:
                continue
            i = 0
            while i < len(tokens):
                positions = real_positions(tokens)
                line_words = [tokens[p] for p in positions]
                count = len(old)
                hit = None
                for pos in range(i, len(line_words) - count + 1):
                    if line_words[pos : pos + count] == old and (
                        not context
                        or (
                            line_words[max(0, pos - context) : pos] == before[-context:]
                            and line_words[pos + count : pos + count + context] == after[:context]
                        )
                    ):
                        hit = pos
                        break
                if hit is None:
                    break
                # an insertion that is there already is left alone
                if not old and line_words[hit : hit + len(new)] == new:
                    i = hit + 1
                    continue
                tokens = splice(tokens, positions, hit, count, new)
                i = hit + len(new) + 1
        return tokens

    def edits(self, tokens, errs):
        """possible small changes, the likely ones first"""
        step = Step(tokens, errs)
        if not step.positions:
            return
        yield from self.known_edits(step)
        yield from self.neighbours_change_places(step)
        yield from self.names_change_places(step)
        yield from self.line_groups_change_places(step)
        yield from self.unknown_names(step)
        yield from self.named_argument(step)
        yield from self.missing_fields(step)
        yield from self.one_more_argument(step)
        yield from self.more_tuple_fields(step)
        yield from self.similar_names(step)
        yield from self.opened_definitions(step)
        yield from self.wider_patterns(step)
        yield from self.new_names(step)
        yield from self.case_line_names(step)
        yield from self.intro_names(step)
        yield from self.pattern_parts(step)
        yield from self.library_lookup(step)
        yield from self.projections(step)
        yield from self.one_word_more_or_less(step)
        yield from self.fewer_rewrite_rules(step)
        yield from self.automation(step)

    # 1
    def known_edits(self, step):
        """edits known from this change: same words, with and without the words around them"""
        line = step.words
        for with_context in (1, 0):
            for pos in step.near:
                for before, old, new, after in self.pool:
                    count = len(old)
                    if (
                        count
                        and line[pos : pos + count] == old
                        and (
                            not with_context
                            or line[max(0, pos - 1) : pos] == before[-1:]
                            or line[pos + count : pos + count + 1] == after[:1]
                        )
                    ):
                        yield step.splice(pos, count, new)
                    if not count and with_context:
                        if line[max(0, pos - 1) : pos] == before[-1:] and line[pos : pos + 1] == after[:1]:
                            yield step.splice(pos, 0, new)

    # 1b
    def neighbours_change_places(self, step):
        """two neighbours have changed places: in a tuple or pattern, in a list, in an `and`"""
        message = step.message
        if not any(sign in message for sign in ("mismatch", "nsolved", "pattern", "failed")):
            return
        near_names = step.names_near()
        pairs = self.tuple_neighbours(step, near_names)
        bound = self.bound_names(step)
        yield from self.swap_names_of_step(step, bound, near_names)
        yield from self.swap_in_tuples(step, pairs, near_names)
        yield from self.swap_bound_names(step, bound, near_names)
        yield from self.swap_where_bound_and_used(step, pairs)
        yield from self.swap_binder_names(step, near_names)
        yield from self.swap_operator_sides(step)
        yield from self.swap_in_iff(step)
        yield from self.reorder_by_automation(step)
        yield from self.rewrap_named_pair(step)

    def tuple_neighbours(self, step, near_names):
        """All pairs of neighbours in `⟨...⟩` that could be exchanged, the likely ones first."""
        line, first, last = step.words, step.first, step.last
        pairs = []
        for pos in range(min(len(line) - 1, last + 60), -1, -1):
            if line[pos] != "⟨":
                continue
            close = closing_bracket(line, pos)
            if not close:
                continue
            marks = [pos] + commas(line, pos, close) + [close]
            if len(marks) < 3:
                continue
            for q in range(len(marks) - 2):
                one, two = line[marks[q] + 1 : marks[q + 1]], line[marks[q + 1] + 1 : marks[q + 2]]
                if one == two or not one or not two or len(one) + len(two) > 60:
                    continue
                hot = bool(near_names & ({word.split(".")[0] for word in one + two}))
                binds = any(word in ("obtain", "rintro", "rcases", "fun") for word in line[max(0, pos - 3) : pos])
                inside = pos <= last and close >= first
                pairs.append(Pair(not (inside or (hot and binds)), not hot, abs(pos - first), q, *marks[q : q + 3]))
        # the pair that holds the failing word itself comes first
        pairs.sort(key=lambda p: (not (p.left < first < p.right and p.right - p.left < 30),) + p)
        return pairs

    def bound_names(self, step):
        """Where names are bound before the error: after `have`, and after `intro` or in patterns."""
        line, first = step.words, step.first

        def plain(pos):
            """Is the word at `pos` a simple name that can be bound?"""
            return re.match(r"^[a-zA-Z_][\w']*$", line[pos]) and line[pos] != "_"

        # `have name : type` is not here: with another name it would say something false to the reader
        after_have = [
            pos
            for pos in range(1, first)
            if plain(pos) and line[pos - 1] == "have" and line[pos + 1 : pos + 2] != [":"]
        ]
        in_pattern = [
            pos
            for pos in range(1, first)
            if plain(pos)
            and (line[pos - 1] == "intro" or line[pos - 1] in ("⟨", ",") and line[pos + 1 : pos + 2] in (["⟩"], [","]))
        ]
        return [after_have, in_pattern]

    def swap_names_of_step(self, step, bound, near_names):
        """the names of this step, each with the one bound next to it, where they are bound"""
        line = step.words
        for binders in bound:
            for i in [i for i in range(len(binders) - 1, -1, -1) if line[binders[i]] in near_names][:4]:
                for beside in (i + 1, i - 1):
                    if 0 <= beside < len(binders) and line[binders[i]] != line[binders[beside]]:
                        yield swap_tokens(step.tokens, step.positions, binders[i], binders[beside])

    def swap_in_tuples(self, step, pairs, near_names):
        """Exchange neighbours in tuples: pairs that worked before, the same pair at several places, then one by one."""
        line, positions = step.words, step.positions

        def sides(left, middle, right):
            """The words of the two neighbours."""
            return (tuple(line[left + 1 : middle]), tuple(line[middle + 1 : right]))

        def worked(pair):
            """Did this exchange, in either direction, help before?"""
            both = sides(*pair[4:])
            return both in self.pairs or both[::-1] in self.pairs

        # an exchange that helped before comes first, in both directions
        pairs.sort(key=lambda p: not worked(p))
        for pair in [p for p in pairs if worked(p)]:
            self.tag = sides(*pair[4:])
            yield swap_parts(step.tokens, positions, *pair[4:])
        self.tag = None
        # the same two neighbours at several places at once
        groups = collections.OrderedDict()
        for pair in pairs:
            groups.setdefault(frozenset(sides(*pair[4:])), []).append(pair[4:])
        used = 0
        for key, places in groups.items():
            places = sorted(set(places))
            if (
                len(key) != 2
                or not 2 <= len(places) <= 4
                or not any(word.split(".")[0] in near_names for side in key for word in side)
            ):
                continue
            used += 1
            if used > 6:
                break
            for bits in sorted(range(1, 2 ** len(places)), key=lambda b: -bin(b).count("1")):
                if bin(bits).count("1") < 2:
                    continue
                swapped = list(step.tokens)
                chosen = [places[i] for i in range(len(places)) if bits >> i & 1]
                count = len(chosen)
                if any(
                    chosen[i][2] > chosen[i + 1][0] and not (chosen[i + 1][2] <= chosen[i][1]) for i in range(count - 1)
                ):
                    continue
                if any(
                    chosen[i][0] < chosen[n][0] < chosen[i][2] for i in range(count) for n in range(count) if i != n
                ):
                    continue
                for place in sorted(chosen, reverse=True):
                    swapped = swap_parts(swapped, positions, *place)
                self.tag = sides(*places[0])
                yield swapped
        self.tag = None
        for pair in pairs[:70]:
            self.tag = sides(*pair[4:])
            yield swap_parts(step.tokens, positions, *pair[4:])
        self.tag = None

    def swap_bound_names(self, step, bound, near_names):
        """two bound names change places where they are bound: `have a := ..` and `have b := ..`, patterns, `intro`"""
        line = step.words
        done = set()
        for distance in (1, 2, 3):
            for binders in bound:
                for i in [i for i in range(len(binders) - 1, -1, -1) if line[binders[i]] in near_names][:8]:
                    for beside in (i - distance, i + distance):
                        if not 0 <= beside < len(binders):
                            continue
                        one, two = sorted((binders[i], binders[beside]))
                        if line[one] == line[two] or (one, two) in done:
                            continue
                        done.add((one, two))
                        yield swap_tokens(step.tokens, step.positions, one, two)

    def swap_where_bound_and_used(self, step, pairs):
        """a swap where the names are bound together with one where they are used"""
        tokens, positions = step.tokens, step.positions
        where_bound = [p for p in pairs if p.left < step.start][:6]
        where_used = [p for p in pairs if p.left >= step.start][:6]
        for bound in where_bound:
            for used in where_used:
                if bound.right < used.left:
                    yield (
                        tokens[: positions[bound.left] + 1]
                        + tokens[positions[bound.middle] + 1 : positions[bound.right]]
                        + [",", " "]
                        + tokens[positions[bound.left] + 1 : positions[bound.middle]]
                        + tokens[positions[bound.right] : positions[used.left] + 1]
                        + tokens[positions[used.middle] + 1 : positions[used.right]]
                        + [",", " "]
                        + tokens[positions[used.left] + 1 : positions[used.middle]]
                        + tokens[positions[used.right] :]
                    )

    def swap_binder_names(self, step, near_names):
        """names of `fun`, `intro` and of case lines"""
        line = step.words
        for pos in range(min(len(line) - 2, step.last + 6), max(0, step.start - 60), -1):
            if (
                re.match(r"^[a-z_][\w']*$", line[pos])
                and re.match(r"^[a-z_][\w']*$", line[pos + 1])
                and line[pos] != line[pos + 1]
                and (line[pos - 1] in ("fun", "intro", "rintro") or line[pos - 1][0].isalpha())
                and {line[pos], line[pos + 1]} & near_names
            ):
                yield step.splice(pos, 2, [line[pos + 1], line[pos]])

    def swap_operator_sides(self, step):
        """the two sides of an operator: at all places with the same sides, then one by one"""
        line, positions = step.words, step.positions
        places = []
        for pos in range(len(line)):
            if line[pos] in ("||", "&&", "∨", "∧"):
                start, end = operands(line, pos)
                lhs, rhs = line[start:pos], line[pos + 1 : end]
                if lhs and rhs and lhs != rhs and len(lhs) + len(rhs) < 50:
                    places.append((start, pos, end, lhs, rhs))

        def turned(chosen):
            """The proof with the sides of these operators exchanged."""
            tokens = list(step.tokens)
            for start, pos, end, lhs, rhs in sorted(chosen, reverse=True):
                middle = spaced(rhs) + [" ", line[pos], " "] + spaced(lhs)
                tokens = tokens[: positions[start]] + middle + tokens[positions[end - 1] + 1 :]
            return tokens

        # only places that do not lie inside the one before
        apart = [place for i, place in enumerate(places) if i == 0 or place[0] >= places[i - 1][2]]
        if apart and len(apart) < 12:
            yield turned(apart)
            yield commute(turned(apart))
            for operator in ("||", "&&", "∨", "∧"):
                group = [place for place in apart if line[place[1]] == operator]
                if group and len(group) < len(apart):
                    yield turned(group)
                    yield commute(turned(group))
            for place in apart[:6]:
                yield turned([place])

    def swap_in_iff(self, step):
        """two neighbours of a chain of `and` have changed places: said as a person would"""

        def anonymous(parts):
            """Write the parts as `⟨a, b, c⟩`."""
            return "⟨" + ", ".join(parts) + "⟩"

        for pos in range(max(0, step.start), min(len(step.words), step.last + 2)):
            if step.words[pos] == "Iff.rfl":
                for n in range(1, 13):
                    for rest in (["r"], []):
                        hyps = [f"h{i}" for i in range(1, n + 2)]
                        before = hyps + rest
                        after = hyps[: n - 1] + [hyps[n], hyps[n - 1]] + rest
                        forth = f"fun {anonymous(before)} => {anonymous(after)}"
                        back = f"fun {anonymous(after)} => {anonymous(before)}"
                        yield step.replace(pos, pos, tokenize(f"⟨{forth}, {back}⟩"))

    def reorder_by_automation(self, step):
        """the same facts in another order: left to the automation"""
        for pos in range(max(0, step.start), min(len(step.words), step.last + 2)):
            if step.words[pos] == "Iff.rfl":
                for proof in REORDER_PROOFS:
                    yield step.replace(pos, pos, tokenize(proof))

    def rewrap_named_pair(self, step):
        """The argument that Lean says does not fit, with its two parts turned or left to the automation."""
        found = re.search(ARGUMENT_MISMATCH, step.message)
        if not found:
            return
        wanted = words(found.group(1))
        for pos in range(max(0, step.start - 2), min(len(step.words), step.last + 20)):
            if wanted and len(wanted) < 30 and step.words[pos : pos + len(wanted)] == wanted:
                last = pos + len(wanted) - 1
                source = step.source(pos, last)
                for wrapper in PAIR_WRAPPERS:
                    yield step.replace(pos, last, tokenize(wrapper.format(e=source)))
                break

    # 1d
    def names_change_places(self, step):
        """two names change places where they are used in the same way: `f 8 a .. f 8 b`"""
        line, first = step.words, step.first
        used = [
            pos
            for pos in range(max(1, step.start - 40), min(len(line), step.last + 60))
            if is_name(line[pos]) and line[pos] not in NOT_SWAPPED
        ]
        found = []
        for x in used:
            for y in used:
                if (
                    x < y <= x + 60
                    and line[x] != line[y]
                    and line[x - 1] == line[y - 1]
                    and line[x + 1 : x + 2] == line[y + 1 : y + 2]
                    and line[x - 1] not in ("⟨", ",")
                ):
                    found.append((abs(x - first) + abs(y - first), x, y))
        for _, x, y in sorted(found)[:40]:
            yield swap_tokens(step.tokens, step.positions, x, y)

    # 1c
    def line_groups_change_places(self, step):
        """groups of lines change places: here, and where the names of this step were bound"""
        lines = step.text.split("\n")
        here = step.text.count("\n", 0, step.char_from)

        def depth(line):
            """How far a line is indented."""
            return len(line) - len(line.lstrip(" ·"))

        near_names = step.names_near()
        binding = [
            i
            for i in range(here - 1, 0, -1)
            if near_names & set(re.findall(r"[^\W\d][\w']*", lines[i]))
            and re.match(r"\s*(have|obtain|rcases|refine|exact|·)", lines[i])
        ][:6]
        for spot in dict.fromkeys([here, here - 1] + binding + [here - 2, here - 3]):
            for size1, size2 in ((1, 1), (2, 2), (1, 2), (2, 1), (3, 3), (4, 4)):
                for start in range(spot - size1 - size2 + 1, spot + 1):
                    end = start + size1 + size2
                    if start < 1 or end > len(lines):
                        continue
                    upper, lower = lines[start : start + size1], lines[start + size1 : end]
                    if upper == lower or not upper[0].strip() or not lower[0].strip():
                        continue
                    if depth(upper[0]) != depth(lower[0]):
                        continue
                    if any(depth(x) < depth(upper[0]) for x in upper + lower):
                        continue
                    yield tokenize("\n".join(lines[:start] + lower + upper + lines[end:]))

    # 2
    def unknown_names(self, step):
        """an unknown name: the closest known one"""
        found = re.search(r"[Uu]nknown (?:identifier|constant) `([^`]+)`", step.message)
        if not found:
            return
        for _, old, new, _ in self.pool:
            if len(old) == 1 and len(new) == 1 and old[0].split(".")[-1] == found.group(1).split(".")[-1]:
                for pos in step.near:
                    if step.words[pos].split(".")[-1] == old[0].split(".")[-1]:
                        yield step.splice(pos, 1, new)

    # 2a
    def named_argument(self, step):
        """what the message names: the argument that does not fit"""
        found = re.search(ARGUMENT_MISMATCH, step.message) or re.search(
            r"Type mismatch\n\s+([\s\S]*?)\nhas type", step.message
        )
        if not found:
            return
        wanted = words(found.group(1))
        if wanted and len(wanted) < 40:
            for pos in step.hits(wanted):
                last = pos + len(wanted) - 1
                source = step.source(pos, last)
                bracketed = "(" + source + ")" if len(wanted) > 1 else source
                for wrapper in ARGUMENT_WRAPPERS:
                    yield step.replace(pos, last, tokenize(wrapper.format(e=source, q=bracketed)))

    def missing_fields(self, step):
        """what the message names: the fields that are missing"""
        found = re.search(r"Fields missing: ((?:`[^`]+`(?:, )?)+)", step.message)
        if not found:
            return
        added = ", ".join(
            field + " := by first | assumption | rfl | omega | simp_all | exact?"
            for field in re.findall(r"`([^`]+)`", found.group(1))
        )
        for pos in range(min(len(step.words) - 1, step.last + 60), step.first - 1, -1):
            if step.words[pos] == "}":
                at = step.positions[pos]
                head, tail = "".join(step.tokens[:at]), "".join(step.tokens[at:])
                yield tokenize(head.rstrip() + ", " + added + " " + tail)
                break

    # 2a'
    def one_more_argument(self, step):
        """a function that takes one thing more than it did: a name the program has got, one of the statement, or `_`"""
        found = re.search(
            r"The argument\n\s+([\s\S]*?)\nhas type\n\s+([\s\S]*?)\n(?:of sort [^\n]*\n)?(?:but|of)", step.message
        )
        if not (found and ("in the application" in step.message or "mismatch" in step.message)):
            return
        line = step.words
        wanted = words(found.group(1))
        from_edits = [
            name
            for _, old, new, _ in self.pool
            if len(new) - len(old) in (1, 2)
            for name in new
            if is_name(name) and name not in old and "." not in name
        ]
        from_proof = [name for name in line if re.match(r"^[a-z][\w']*$", name) and name not in NOT_ARGUMENTS]
        candidates = list(dict.fromkeys(self.fresh + from_edits + from_proof))[:16]
        for pos in step.hits(wanted):
            is_function = "→" in found.group(2)
            last = pos + len(wanted) - 1
            source = step.source(pos, last)
            for name in ["_"] + candidates:
                if is_function:
                    yield step.replace(pos, last, tokenize("(" + source + " " + name + ")"))
                in_brackets = pos and line[pos - 1] == "(" and len(wanted) > 1
                yield step.splice(pos - 1 if in_brackets else pos, 0, [name])

    def more_tuple_fields(self, step):
        """A `⟨...⟩` that needs more parts: add one, two or three that automation fills."""
        if not ("Insufficient number of fields" in step.message or "nsolved goals" in step.message):
            return
        for pos in range(step.first, min(len(step.words), step.last + 2)):
            if step.words[pos] == "⟨":
                close = closing_bracket(step.words, pos)
                if close:
                    at = step.positions[close]
                    for many in (1, 2, 3):
                        extra = tokenize(", (by first | assumption | rfl | omega | simp_all | exact?)" * many)
                        yield step.tokens[:at] + extra + step.tokens[at:]
                    break

    # 2aa
    def similar_names(self, step):
        """a name of this step that is gone or does not fit: names of the file like it, or the same name elsewhere"""
        if not self.names:
            return
        for pos in sorted(
            range(step.start, min(len(step.words), step.last + 10)), key=lambda pos: abs(pos - step.first)
        ):
            word = step.words[pos]
            if (
                len(word) > 3
                and re.match(r"[^\W\d]", word)
                and (
                    "_" in word
                    or "." in word
                    or (unknown := re.search(r"nknown (?:identifier|constant) `([^`]+)`", step.message))
                    and unknown.group(1) == word
                )
            ):
                same_end = [n for n in self.names if n.split(".")[-1] == word.split(".")[-1] and n != word][:4]
                alike = [n for n in difflib.get_close_matches(word, self.names, 8, 0.55) if n != word]
                for name in dict.fromkeys(same_end + alike):
                    yield step.splice(pos, 1, [name])
            if "." in word and re.match(r"[^\W\d]", word) and not word.endswith("."):
                yield step.splice(pos, 1, [word.split(".", 1)[1]])

    # 2ab
    def opened_definitions(self, step):
        """definitions that the program has got: opened in this step"""
        text, code_start = step.text, step.line_start + len(step.indent)
        for definition in self.defs[:8]:
            for pos in range(step.start, min(len(step.words), step.last + 4)):
                if step.words[pos] == "[":
                    yield step.splice(pos + 1, 0, [definition, ","])
            if step.line_start:
                yield tokenize(text[:code_start] + f"(try unfold {definition} at *); " + text[code_start:])

    # 2ac
    def wider_patterns(self, step):
        """a pattern name that now holds more than it did"""
        line = step.words
        window = range(step.start, min(len(line), step.last + 2))
        plain = {line[pos] for pos in window if re.match(r"^[a-z][\w']*$", line[pos])}
        for name in sorted(plain, key=lambda name: (name not in step.message, name)):
            for pos in range(step.first, 0, -1):
                if (
                    line[pos] == name
                    and line[pos - 1] in ("⟨", ",")
                    and pos + 1 < len(line)
                    and line[pos + 1] in ("⟩", ",")
                ):
                    for pattern in (
                        ["⟨", "_", ",", name, "⟩"],
                        ["⟨", name, ",", "_", "⟩"],
                        ["⟨", name, "⟩"],
                        ["⟨", "_", ",", "_", ",", name, "⟩"],
                    ):
                        yield step.splice(pos, 1, pattern)
                    break

    # 2b
    def new_names(self, step):
        """a name new in the statement or inserted by this change, handed on as argument or part"""
        line = step.words
        inserted = [
            new[0] for _, old, new, _ in self.pool if not old and len(new) == 1 and re.match(r"[^\W\d]", new[0])
        ]
        for name in list(dict.fromkeys(self.fresh + inserted))[:5]:
            for pos in range(step.start, min(len(line), step.last + 14)):
                if (
                    pos
                    and re.match(r"[\w⟨(_?.@]", line[pos])
                    and re.match(r"[\w⟩).'!]", line[pos - 1][-1])
                    and line[pos] not in NOT_BEFORE_NAME
                ):
                    yield step.splice(pos, 0, [name])
            for pos in range(step.start, min(len(line), step.last + 40)):
                if line[pos] == "⟩":
                    yield step.splice(pos, 0, [",", name])

    # 2c
    def case_line_names(self, step):
        """the line of a case: one more name somewhere in front of the arrow, or one less"""
        line = step.words
        for pos in range(step.first, -1, -1):
            if line[pos] == "=>":
                bar = pos - 1
                while bar > 0 and line[bar] != "|" and line[bar] != "fun" and pos - bar < 45:
                    bar -= 1
                if line[bar] in ("|", "fun"):
                    for spot in range(pos, bar + (1 if line[bar] == "|" else 0), -1):
                        yield step.splice(spot, 0, ["_"])
                    for spot in range(pos - 1, bar + 1, -1):
                        if re.match(r"^[\w']+$", line[spot]):
                            yield step.delete(spot)
                break

    def intro_names(self, step):
        """One more `_` somewhere among the names of the `intro` that bound a name of this step."""
        line, positions = step.words, step.positions
        for pos in range(step.first, max(-1, step.first - 400), -1):
            if line[pos] in ("intro", "rintro") and step.names_near() & set(line[pos + 1 : pos + 14]):
                end = pos + 1
                while (
                    end < len(line)
                    and re.match(r"^[\w'⟨⟩,-]+$", line[end])
                    and "\n" not in "".join(step.tokens[positions[end - 1] : positions[end]])
                ):
                    end += 1
                for z in range(end, pos, -1):
                    yield step.splice(z, 0, ["_"])
                break

    # 3
    def pattern_parts(self, step):
        """patterns and tuples: one part more or less, here or where a name of this step was bound"""
        line = step.words
        names = step.pattern_words()
        done = set()
        for _, _, pos in sorted(self.tuple_spots(step, names))[:10]:
            if pos in done:
                continue
            done.add(pos)
            close = closing_bracket(line, pos)
            if close:
                yield from self.change_parts(step, names, pos, close)

    def tuple_spots(self, step, names):
        """The `⟨` that may need a change, as (rank, distance, place): smaller comes first."""
        line, first = step.words, step.first
        spots = []
        for pos in range(max(0, step.start - 3), min(len(line), step.last + 40)):
            if line[pos] == "⟨":
                spots.append((0, abs(pos - first), pos))
        for pos in range(first, -1, -1):
            if line[pos] == "⟨":
                close = closing_bracket(line, pos)
                if close and names & set(line[pos:close]):
                    spots.append((1, first - pos, pos))
        # the innermost one around the error first
        for pos in range(first, -1, -1):
            if line[pos] == "⟨":
                close = closing_bracket(line, pos)
                if close and close >= first:
                    spots.append((-1, first - pos, pos))
                    break
        return spots

    def change_parts(self, step, names, pos, close):
        """Add holes to the `⟨...⟩` from word `k` to word `j`, or take one part away."""
        line = step.words
        inner = commas(line, pos, close)
        marks = [pos] + inner + [close]
        binding_words = ("obtain", "rintro", "rcases", "fun", "intro", "⟨")
        is_pattern = any(word in binding_words for word in line[max(0, pos - 2) : pos])
        order = list(range(len(marks) - 1))
        order.sort(key=lambda q: (0 if names & set(line[marks[q] + 1 : marks[q + 1]]) else 1, -q))
        for hole in ["_"] if is_pattern else ["?_", "_"]:
            for q in order[:14]:
                yield step.splice(marks[q] + 1, 0, [hole, ","])
            if not is_pattern and hole == "?_":
                yield step.splice(close, 0, [",", "(", "by", "first", "|", "assumption", "|", "exact?", ")"])
            for many in range(1, 7):
                yield step.splice(close, 0, [",", hole] * many)
            for many in (2, 3, 4):
                yield step.splice(pos + 1, 0, [hole, ","] * many)
        for q in order[:14]:
            if len(marks) > 2:
                yield without_part(step.tokens, step.positions, marks, q)

    # 3b
    def library_lookup(self, step):
        """the part that does not fit is looked up in the library"""
        message, line, first = step.message, step.words, step.first
        if not any(sign in message for sign in ("mismatch", "nknown", "nvalid", "failed to")):
            return
        end = step.last
        if line[first] in OPEN:
            end = closing_bracket(line, first) or step.last
        yield step.replace(first, min(end, len(step.positions) - 1), tokenize("(by exact?)"))
        if line[step.start] in ("exact", "refine", "apply", "rw", "simpa"):
            code_start = step.line_start + len(step.indent)
            yield tokenize(step.text[:code_start] + "exact?" + step.text[step.line_end :])

    # 4
    def projections(self, step):
        """projections, here and in the names of the step"""
        names = step.pattern_words()
        for pos in step.near:
            word = step.words[pos]
            found = re.match(r"^(.*?)((?:\.[12])+)$", word)
            if found:
                head, steps = found.group(1), found.group(2)
                paths = [
                    steps + ".1",
                    steps + ".2",
                    ".2" + steps,
                    steps[:-2] + ".2" + steps[-2:],
                    steps[2:],
                    steps[:-2],
                ]
                paths += [
                    steps[:i] + (".2" if steps[i : i + 2] == ".1" else ".1") + steps[i + 2 :]
                    for i in range(len(steps) - 2, -1, -2)
                ]
                for other in dict.fromkeys(paths):
                    yield step.splice(pos, 1, [head + other]) if head + other else step.tokens
            elif pos >= step.start and word in names and re.match(r"^[a-z]\w*$", word) and ("mismatch" in step.message):
                for end in (".1", ".2"):
                    yield step.splice(pos, 1, [word + end])

    # 5
    def one_word_more_or_less(self, step):
        """one argument, binder or name more or less"""
        line = step.words
        for pos in step.near[:16]:
            if re.match(r"[\w⟨(_]", line[pos]) and pos > 0 and line[pos] not in NOT_BEFORE_HOLE:
                yield step.splice(pos, 0, ["_"])
        for pos in step.near[:12]:
            if re.match(r"^[\w.'!?]+$", line[pos]) and line[pos] not in NOT_DELETED:
                yield step.delete(pos)

    # 6
    def fewer_rewrite_rules(self, step):
        """a rewrite rule less"""
        line = step.words
        for pos in step.near:
            if (
                line[pos] == "["
                and line[max(0, pos - 1)] in ("rw", "only", "simp", "simp_all", "grind", "dsimp", "erw")
                or (line[pos] == "[" and pos >= 2 and line[pos - 2] == "simp")
            ):
                close = closing_bracket(line, pos)
                if close:
                    marks = [pos] + commas(line, pos, close) + [close]
                    for q in range(len(marks) - 1):
                        if len(marks) > 2:
                            yield without_part(step.tokens, step.positions, marks, q)

    # 7
    def automation(self, step):
        """the step is left to the automation, or something is added behind it"""
        text, line_start, line_end = step.text, step.line_start, step.line_end
        code_start = line_start + len(step.indent)
        body = text[code_start:line_end]
        margin = " " * len(step.indent)
        if "unsolved goals" in step.message:
            if commute(step.tokens) != step.tokens:
                yield commute(step.tokens)
            for tactic in LEAF:
                yield tokenize(text[:line_end] + "\n" + margin + "all_goals " + tactic + text[line_end:])
            for tactic in LEAF[:4]:
                yield tokenize(text.rstrip() + "\n  all_goals " + tactic)
        if body and not body.startswith(("have", "obtain", "intro", "rintro", "theorem", ":=")):
            for tactic in LEAF:
                yield tokenize(text[:code_start] + tactic + text[line_end:])
            yield tokenize(text[:line_start] + text[line_end + 1 :])

    def go(self, old, val=None):
        """Mend one theorem: (how or None, new text); `val` is the byte where the proof begins."""
        self.warns = []
        self.changed = None
        statement = ""
        ask = self.ask
        # what stands before `val` is the statement: the search never touches it
        if val:
            encoded = old.encode()
            statement, old = encoded[:val].decode(), encoded[val:].decode()

            # a name that is gone could pass as an implicit variable
            used = {part for word in tokenize(statement) if is_name(word) for part in word.split(".")}
            strict = "set_option autoImplicit false in\n" if used & set(self.gone) else ""

            def ask_statement(candidate):
                """Ask about a statement with `sorry` as its proof."""
                reply = ask(strict + candidate + ":= sorry", 30000)
                shift = len(strict.encode())
                return dict(reply, errs=[dict(e, a=e["a"] - shift, b=e["b"] - shift) for e in reply["errs"]])

            def holds(candidate):
                """Does this statement elaborate?"""
                reply = ask_statement(candidate)
                return not reply.get("cut") and all("declaration uses" in e["m"] for e in reply["errs"])

            if not holds(statement):
                self.changed = self.statement(statement, ask_statement, holds)
                if self.changed is None:
                    return None, None
                statement = self.changed
            offset = len(statement.encode())

            def ask_proof(text, ms, **options):
                """Ask about the proof behind the statement; error places are counted from the proof's start."""
                reply = ask(statement + text, ms, **options)
                for kind in ("errs", "warns"):
                    reply[kind] = [
                        dict(e, a=max(0, e["a"] - offset), b=max(0, e["b"] - offset)) for e in reply.get(kind, [])
                    ]
                return reply

            self.ask = ask_proof
        how, tokens = self.find(old)
        if how and (how != "passes" or self.changed):
            text = "".join(tokens)
            text = self.polish(self.filled.get(text) or text, old)
            how, tokens = (how, [text]) if text else (None, None)
        self.ask = ask
        if how == "passes" and self.changed:
            how = "statement"
        return how, ([statement] + tokens if how else tokens)

    def statement(self, statement, ask, holds):
        """Make a statement elaborate again. `forced`: only where Lean says that a name does not exist any more, and the
        program has one new name for it. Anything else is a proposal for the user, never more."""
        head = DECLARATION.search(statement)
        head = head.end() if head else 0
        self.forced = True
        renamed = statement
        for _ in range(24):
            errs = [e for e in ask(renamed)["errs"] if "declaration uses" not in e["m"]]
            if not errs:
                return renamed if renamed != statement else None
            missing = re.search(r"(?:Invalid field|nknown identifier|nknown constant) `([^`]+)`", errs[0]["m"])
            name = missing.group(1).split(".")[-1] if missing else None
            tokens = tokenize(renamed)
            at = None
            place = 0
            for i, token in enumerate(tokens):
                place += len(token.encode())
                if name in self.gone and place > max(errs[0]["a"], head) and name in token.split("."):
                    at = i
                    break
            if at is None or self.left() < 0:
                break
            tokens[at] = ".".join([self.gone[name] if x == name else x for x in tokens[at].split(".")])
            renamed = "".join(tokens)
        tokens = tokenize(statement[head:])
        self.forced = False
        candidates = [self.apply_all(tokens, context) for context in (2, 1, 0)] + self.learned(tokens)
        keep = self.pool
        for before, old, new, after in keep[:60]:
            self.pool = [[before, old, new, after]] if not old else [[[], old, new, []]]
            if not old or len(old) > 1 or len(old[0]) > 1:
                candidates.append(self.apply_all(tokens, 0 if old else 1))
        self.pool = keep
        seen = {statement}
        for candidate in candidates:
            candidate = statement[:head] + "".join(candidate)
            if candidate not in seen and self.left() > self.budget / 2:
                seen.add(candidate)
                self.n += 1
                if holds(candidate):
                    return candidate

    def polish(self, text, old=""):
        """`first | a | b` becomes the alternative that closes it, and what the linter says is cleaned"""
        text = self.choose_alternatives(text)
        return self.clean_warnings(self.tidy(text, old))

    def choose_alternatives(self, text):
        """Replace each `by first | a | b` by the one alternative that Lean accepts."""
        skipped = 0
        while True:
            tokens = tokenize(text)
            positions = real_positions(tokens)
            line = [tokens[pos] for pos in positions]
            firsts = [pos for pos in range(len(line) - 1) if line[pos] == "by" and line[pos + 1] == "first"][skipped:]
            if not firsts or self.n > 6000 or self.left() < -30:
                return text
            pos = firsts[0]
            in_brackets = pos and line[pos - 1] == "("
            end = closing_bracket(line, pos - 1) if in_brackets else None
            if end is None:
                depth = 0
                end = pos + 2
                while end < len(line) and not (
                    depth == 0
                    and (
                        line[end] in (",", "}", "⟩", ")")
                        or "\n" in "".join(tokens[positions[end - 1] : positions[end]])
                    )
                ):
                    depth += (line[end] in OPEN) - (line[end] in CLOSE)
                    end += 1
            if in_brackets:
                cut_from, cut_to = positions[pos - 1], positions[end] + 1
            else:
                cut_from, cut_to = positions[pos], positions[end - 1] + 1
            hit = False
            for places in self.alternatives(line, pos + 2, end):
                if not places:
                    continue
                tactic = "".join(tokens[positions[places[0]] : positions[places[-1]] + 1])
                if tactic == "rfl":
                    term = tactic
                elif tactic.startswith("exact ") and " " not in tactic[6:]:
                    term = tactic[6:]
                elif tactic.startswith("exact "):
                    term = "(" + tactic[6:] + ")"
                else:
                    term = "(by " + tactic + ")" if in_brackets else "by " + tactic
                candidate = "".join(tokens[:cut_from]) + term + "".join(tokens[cut_to:])
                self.n += 1
                if self.ask(candidate, 30000)["ok"]:
                    text = candidate
                    hit = True
                    break
            if not hit:
                skipped += 1

    def alternatives(self, line, start, end):
        """The word places of each `| ...` branch between `start` and `end`."""
        branches = []
        depth = 0
        current = None
        for q in range(start, end):
            if line[q] == "|" and depth == 0:
                current = []
                branches.append(current)
                continue
            depth += (line[q] in OPEN) - (line[q] in CLOSE)
            if current is not None:
                current.append(q)
        return branches

    def tidy(self, text, old):
        """no more than is needed: tidy spaces, and put old lines back where the proof still holds"""
        was = old.split("\n")
        now = text.split("\n")
        tidied = [
            line
            if line in was
            else re.match(r"\s*", line).group(0) + re.sub(r" {2,}(?!--)", " ", line.strip()).replace(" ,", ",")
            for line in now
        ]
        if tidied != now and self.ask("\n".join(tidied), 30000)["ok"]:
            now = tidied
        if len(was) == len(now):
            changed = [i for i in range(len(was)) if was[i] != now[i]]
            if len(changed) > 1:
                for i in changed[:16]:
                    if self.left() < -30:
                        break
                    candidate = now[:i] + [was[i]] + now[i + 1 :]
                    self.n += 1
                    if self.ask("\n".join(candidate), 30000)["ok"]:
                        now = candidate
        folded = [part for line in now for part in ([line] if line in was else fold(line))]
        if folded != now and self.ask("\n".join(folded), 30000)["ok"]:
            now = folded
        return "\n".join(now)

    def clean_warnings(self, text):
        """Fix unused names and unused `simp` arguments, one at a time; None if the proof does not hold."""
        for _ in range(8):
            reply = self.ask(text, 60000, lint=True)
            # the last word has a run from the beginning, without anything kept from earlier tries
            if not reply["ok"]:
                return None
            self.warns = [w["m"] for w in reply.get("warns", [])]
            for warning in reply.get("warns", []):
                encoded = text.encode()
                marked = encoded[warning["a"] : warning["b"]].decode(errors="ignore")
                candidate = None
                if "unused variable" in warning["m"] and re.match(r"^[\w']+$", marked):
                    candidate = (encoded[: warning["a"]] + b"_" + encoded[warning["b"] :]).decode()
                elif "simp argument is unused" in warning["m"]:
                    head, tail = encoded[: warning["a"]].decode(), encoded[warning["b"] :].decode()
                    candidate = (
                        head + re.sub(r"^\s*,\s*", "", tail)
                        if re.match(r"\s*,", tail)
                        else re.sub(r",\s*$", "", head) + tail
                    )
                if candidate and self.ask(candidate, 60000)["ok"]:
                    text = candidate
                    break
            else:
                break
        return text

    def find(self, old):
        """All single edits first (most repairs are one), then edits on top of the states that got furthest."""
        tokens = tokenize(old)
        start = self.judge(tokens)
        if start[3]["ok"]:
            return "passes", tokens
        size = len(real_positions(tokens))
        self.first = start[2][0]
        queue = []
        counter = 0

        def score(proof, outcome, depth):
            """How good a state is; smaller is better."""
            # words lost are no progress: a deletion must not look better than a repair
            lost = max(0, size - len(real_positions(proof)))
            return outcome[0] + 3 * lost + 2 * depth + (3 * outcome[1])

        def put(proof, outcome, depth, tags=()):
            """Add a state to the queue."""
            nonlocal counter
            counter += 1
            heapq.heappush(queue, (score(proof, outcome, depth), counter, proof, outcome, depth, tags))

        put(tokens, start, 0)
        for context in (2, 1, 0):
            proof = self.apply_all(tokens, context)
            if proof != tokens:
                outcome = self.judge(proof)
                if outcome is None:
                    continue
                if outcome[3]["ok"]:
                    return f"known{context}", proof
                put(proof, outcome, 1)
        for proof in self.learned(tokens):
            if self.left() <= 0:
                break
            outcome = self.judge(proof)
            if outcome is None:
                continue
            if outcome[3]["ok"]:
                return "learned", proof
            if score(proof, outcome, 1) < score(tokens, start, 0):
                put(proof, outcome, 1)
        # one known edit at all its places
        line = [tokens[i] for i in real_positions(tokens)]
        single = []
        for _, old_words, new_words, _ in self.pool:
            if old_words and (old_words, new_words) not in single:
                if any(line[i : i + len(old_words)] == old_words for i in range(len(line))):
                    single.append((old_words, new_words))
        for old_words, new_words in single[:60]:
            if self.left() <= 0:
                break
            keep = self.pool
            self.pool = [[[], old_words, new_words, []]]
            proof = self.apply_all(tokens, 0)
            self.pool = keep
            outcome = self.judge(proof)
            if outcome is None:
                continue
            if outcome[3]["ok"]:
                return "known one", proof
            if score(proof, outcome, 1) < score(tokens, start, 0):
                put(proof, outcome, 1)
        # the generators of states that are not used up, each with the number of tries spent on it
        generators = {}
        turn = 0
        while queue and self.left() > 0 and self.n < 6000:
            # best state first, in slices: as soon as an edit moves the error on, the search goes on from there
            turn += 1
            if turn % 2 == 0:
                # every second slice goes to the state with the fewest edits: what looked like progress may be none
                entry = min(queue, key=lambda e: (e[4], e[0]))
                queue.remove(entry)
                heapq.heapify(queue)
            else:
                entry = heapq.heappop(queue)
            _, number, state, state_outcome, depth, tags = entry
            state_score = score(state, state_outcome, depth)
            generator, spent = generators.pop(number, (None, 0))
            if generator is None:
                generator = self.edits(state, state_outcome[2])
                if self.best is None or state_outcome[0] < self.best[0]:
                    first_message = state_outcome[2][0]["m"][:600]
                    self.best = (state_outcome[0], depth, self.n, first_message, "".join(state))
            self.pairs = list(tags)
            used_up = True
            for _ in range(60):
                self.tag = None
                proof = next(generator, None)
                tag = self.tag
                if proof is None or self.left() <= 0:
                    break
                outcome = self.judge(proof, lambda outcome: score(proof, outcome, depth + 1) < state_score)
                if outcome is None:
                    continue
                spent += 1
                if outcome[3]["ok"]:
                    return "search", proof
                if score(proof, outcome, depth + 1) < state_score:
                    put(proof, outcome, depth + 1, tags + ((tag,) if tag and tag not in tags else ()))
                    if outcome[0] < state_outcome[0] - 3:
                        used_up = False
                        break
            else:
                used_up = False
            if not used_up and spent < (500 if depth == 0 else 220):
                counter += 1
                generators[counter] = (generator, spent)
                heapq.heappush(queue, (state_score + spent / 8, counter, state, state_outcome, depth, tags))
        return None, None


HERE = os.path.dirname(os.path.abspath(__file__))
AUTOMATION = ("grind", "simp_all", "omega")


def run(*command):
    """Run a command and keep what it prints."""
    return subprocess.run(command, capture_output=True, text=True)


def hunks(old_text, new_text, small):
    """The small changes between two texts, each with two words before and after."""
    old, new = words(old_text), words(new_text)
    found = []
    for op, old_from, old_to, new_from, new_to in difflib.SequenceMatcher(None, old, new, autojunk=False).get_opcodes():
        if op != "equal" and old_to - old_from <= small and new_to - new_from <= small:
            before, after = tuple(old[max(0, old_from - 2) : old_from]), tuple(old[old_to : old_to + 2])
            found.append((before, tuple(old[old_from:old_to]), tuple(new[new_from:new_to]), after))
    return found


def path(module):
    """The file of a Lean module."""
    return module.replace(".", "/") + ".lean"


def definition_names(text):
    """The names of the `def` and `abbrev` in a Lean text."""
    return {m.group(2) for m in DECLARATION.finditer(text) if m.group(1) in ("def", "abbrev")}


class Tree:
    """What the change teaches: edits of the program, repairs that you made already, and the repairs found on the way."""

    def __init__(self, since):
        """Read from git what changed since `since`."""
        self.edits = collections.Counter()
        self.defs = []
        self.tpl = collections.Counter()
        self.lock = threading.Lock()
        diff = run("git", "diff", "--name-status", "--no-renames", since, "--", "Percolator")
        if diff.returncode:
            sys.exit(diff.stderr)
        changed = [line.split("\t")[:2] for line in diff.stdout.splitlines()]
        changed = [(how, file) for how, file in changed if file.endswith(".lean") and how != "D"]
        program = [(how, file) for how, file in changed if "/Proofs/" not in file]
        renames = collections.defaultdict(set)
        for how, file in changed:
            old = run("git", "show", f"{since}:{file}").stdout if how == "M" else ""
            with open(file) as source:
                new = source.read()
            if (how, file) not in program:
                self.edits.update(h for h in hunks(old, new, 12) if how == "M")
                continue
            found = hunks(old, new, 40)
            few = len(program) == 1
            self.edits.update(h for h in found if h[1] and h[2] and (few or len(h[1]) <= 3 and len(h[2]) <= 3))
            for _, was, now, _ in found:
                if len(was) == len(now) == 1 and is_name(was[0]) and is_name(now[0]):
                    pairs = list(zip(was[0].split("."), now[0].split(".")))
                    different = [(x, y) for x, y in pairs if x != y]
                    if len(different) == 1 and was[0].count(".") == now[0].count("."):
                        renames[different[0][0]].add(different[0][1])
            if how == "M":
                self.tpl.update(templates(old, new))
            self.defs += sorted(definition_names(new) - definition_names(old))
        # a name that the change replaced by one new name only; whether it is gone at some place, Lean says
        self.gone = {x: next(iter(ys)) for x, ys in renames.items() if len(ys) == 1 and len(x) > 1}
        self.empty = not program

    def learn(self, old, new):
        """A repair that holds teaches the next ones."""
        with self.lock:
            self.edits.update(hunks(old, new, 12))

    def pool(self):
        """The known edits, the most frequent first, as the lists that `Mender` takes."""
        with self.lock:
            edits = list(self.edits.items())
        totals = collections.Counter()
        for (_, old, new, _), count in edits:
            totals[(old, new)] += count
        ranked = sorted(edits, key=lambda x: (-totals[(x[0][1], x[0][2])], -x[1], x[0]))
        return [[list(x) for x in hunk] for hunk, _ in ranked[:400]]

    def names(self, file, before, old):
        """Theorems and definitions the proof could mean: earlier ones in its file, and imported ones."""
        wanted = {w.split(".")[-1] for w in words(old) if len(w) > 3}
        found = [m.group(2) for m in DECLARATION.finditer(before)]
        seen = set()
        todo = [open(file).read()]
        while todo:
            for module in re.findall(r"^(?:public )?import (Percolator[\w.]*)", todo.pop(), re.M):
                if module in seen or not os.path.exists(path(module)):
                    continue
                seen.add(module)
                text = open(path(module)).read()
                todo.append(text)
                found += [x.group(2) for x in DECLARATION.finditer(text) if x.group(2).split(".")[-1] in wanted]
        return list(dict.fromkeys(found))[:500]


class Lean:
    """The Lean process that replays one file and judges texts. It never blocks longer than it was given."""

    def __init__(self, file, module):
        """Start it."""
        command = ["lake", "env", "lean", "--run", HERE + "/Mend.lean", file, module]
        pipe = subprocess.PIPE
        self.process = subprocess.Popen(command, stdin=pipe, stdout=pipe, stderr=pipe, text=True, bufsize=1)
        self.lines = queue.Queue()
        self.errors = []
        threading.Thread(target=self.listen, daemon=True).start()
        threading.Thread(target=lambda: self.errors.extend(self.process.stderr), daemon=True).start()

    def listen(self):
        """Pass the lines on; None when Lean has ended."""
        for line in self.process.stdout:
            if line.startswith("{"):
                self.lines.put(json.loads(line))
        self.lines.put(None)

    def read(self, seconds):
        """The next message, or None at the end."""
        try:
            return self.lines.get(timeout=seconds)
        except queue.Empty:
            self.process.kill()
            raise EOFError("Lean gave no answer in time")

    def ask(self, text, ms, **options):
        """Judge one text. Options: take (go on behind it), lint (also warnings), stop (at the first error), goal."""
        try:
            self.process.stdin.write(json.dumps(dict(options, text=text, ms=int(ms))) + "\n")
            self.process.stdin.flush()
        except OSError:
            raise EOFError("Lean stopped")
        reply = self.read(ms / 1000 + 120)
        if reply is None:
            raise EOFError("Lean stopped: " + "".join(self.errors)[-300:])
        return reply

    def close(self):
        """End it."""
        self.process.kill()
        self.process.wait()


def automation(old, new):
    """Tactics that search, and that the old proof did not use: such a step holds, but tells nobody why."""
    count = collections.Counter(words(new))
    count.subtract(words(old))
    return [tactic for tactic in AUTOMATION if count[tactic] > 0]


def notes(old, new, mender, left):
    """What a reader should know about a mend."""
    found = []
    if mender.changed:
        found.append("its STATEMENT got the new names of the program: " + " ".join(mender.changed.split()))
    if automation(old, new):
        found.append("holds by " + ", ".join(automation(old, new)) + ": look if you want to say why")
    if any(len(line) > 120 for line in new.split("\n")) and not any(len(line) > 120 for line in old.split("\n")):
        found.append("has a line over 120 columns")
    below = [item["name"] for item in left if item["name"] in words(new)]
    if below:
        found.append("uses " + ", ".join(below) + ", which is not proved")
    return found


def task(lean, file, source, job, name, mender):
    """A theorem that is left, with all that a model needs: a task of lean-svm/scripts/lean_prover.py."""
    text = job["text"]
    encoded = text.encode()
    statement, proof = encoded[: job["val"]].decode().rstrip(), encoded[job["val"] :].decode()
    reply = lean.ask(text, 60000, goal=True)
    first = (reply["errs"] or [dict(a=0, m="timeout")])[0]
    line = job["line"] + encoded[: first["a"]].decode(errors="ignore").count("\n")
    hint = [f"The program changed and this old proof broke. Repair it: keep what still fits.\n\n{proof}"]
    hint.append(f"Lean says at line {line - job['line'] + 1} of the theorem:\n{first['m']}")
    if reply.get("goal"):
        hint.append("The goal there:\n" + reply["goal"])
    best = mender.best if mender else None
    if best and best[1]:
        hint.append(f"This edit gets further, but not through. Lean then says: {best[3]}\n\n{best[4]}")
    return dict(
        name=name,
        file=file,
        line=line,
        error=first["m"],
        header=source[: len(source.encode()[: job["from"]].decode())],
        statement=statement,
        old=text,
        hint="\n\n".join(hint),
    )


def mend_file(tree, module, secs):
    """Mend the broken theorems of one file and write it; returns what was mended and what is left."""
    file = path(module)
    with open(file, "rb") as handle:
        content = handle.read()
    source = content.decode()
    if "\r" in source:
        return [], [dict(name="-", file=file, line=1, error="has carriage returns: not read")]
    edits, done, left, broken = [], [], [], set()
    lean = Lean(file, module)
    try:
        while True:
            job = lean.read(1800)
            if job is None:
                if lean.process.wait():
                    raise EOFError("Lean stopped: " + "".join(lean.errors)[-300:])
                break
            if job["kind"] != "broken":
                continue
            text = job["text"]
            match = DECLARATION.search(text)
            name = match.group(2) if match else text.split("\n")[0][:60]
            first = (job["errs"] or [{"m": "timeout"}])[0]["m"]
            if job["val"] is None:
                # an audit fails as long as a theorem is left
                if match or not left:
                    left.append(dict(name=name, file=file, line=job["line"], error="no theorem: " + first))
                if match:
                    broken.add(name)
                lean.ask("section end", 600000, take=True)
                continue
            statement = text.encode()[: job["val"]].decode()
            behind = sorted(broken & set(words(text)))
            if behind:
                left.append(dict(name=name, file=file, line=job["line"], error="not tried, it uses " + behind[0]))
                broken.add(name)
                lean.ask("section end", 600000, take=True)
                continue
            limit = int(min(20000, max(4000, 5 * job["ms"])))
            names = tree.names(file, source[: len(content[: job["from"]].decode())], text)
            templates_ = [template for template, _ in tree.tpl.most_common(40)]
            mender = Mender(
                lean.ask, tree.pool(), secs, limit, names=names, defs=tree.defs[:8], tpl=templates_, gone=tree.gone
            )
            started = time.time()
            how, pieces = mender.go(text, job["val"])
            if how and mender.forced:
                mended = "".join(pieces)
                seconds = time.time() - started
                known = notes(text, mended, mender, left) + [w for w in mender.warns if "not explicitly" not in w]
                tree.learn(text, mended)
                edits.append((job["from"], job["to"], mended))
                done.append(dict(name=name, file=file, line=job["line"], tries=mender.n, s=seconds, notes=known))
                lean.ask(mended, 600000, take=True)
                continue
            item = task(lean, file, source, job, name, mender)
            if how:
                item["proposal"] = "".join(pieces)
            left.append(item)
            # what stands behind it is tried with its statement taken for granted; this text is never written
            if not lean.ask(statement + ":= sorry", 600000, take=True)["errs"][0]["m"].startswith("declaration uses"):
                broken.add(name)
    except EOFError as stopped:
        left.append(dict(name="-", file=file, line=0, error=str(stopped)))
    lean.close()
    if edits:
        for begin, end, mended in sorted(edits, reverse=True):
            content = content[:begin] + mended.encode() + content[end:]
        with open(file, "rb") as handle:
            if handle.read() != source.encode():
                return [], left + [dict(name="-", file=file, line=0, error="you changed it meanwhile: nothing written")]
        with open(file + ".mend", "wb") as handle:
            handle.write(content)
        os.replace(file + ".mend", file)
    return done, left


def parse_arguments():
    """Read the command line."""
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--since", help="the change starts here (default: where you left origin/main)")
    parser.add_argument("--secs", type=float, default=60, help="seconds to search for one theorem (default: 60)")
    parser.add_argument("--jobs", type=int, default=3, help="files at the same time (default: 3)")
    parser.add_argument("--left", metavar="FILE", help="write what is left as tasks for lean_prover.py")
    parser.add_argument("modules", nargs="*", default=["Percolator"], help="modules or files (default: Percolator)")
    args = parser.parse_args()
    args.modules = [x[:-5].replace("/", ".") if x.endswith(".lean") else x for x in args.modules]
    return args


def report(done, left):
    """Print the theorems of one file that were mended and those that were not."""
    for x in done:
        print(f"mended  {x['file']}:{x['line']} {x['name']} ({x['tries']} tries, {x['s']:.0f} s)", flush=True)
        for note in x["notes"]:
            print("        " + note.splitlines()[0], flush=True)
    for x in left:
        print(f"left    {x['file']}:{x['line']} {x['name']}: {' '.join(x['error'].split())[:200]}", flush=True)
        if "proposal" in x:
            print("        only with another STATEMENT, and that is yours to decide:\n" + x["proposal"], flush=True)


def build(modules, *options):
    """Run `lake build`: (did it pass, modules that failed, what it printed)."""
    result = run("lake", "build", *options, *modules)
    failed = re.findall(r"^✖ \[\d+/\d+\] \w+ (\S+)", result.stdout, re.M)
    return not result.returncode, list(dict.fromkeys(failed)), result.stdout + result.stderr


def main():
    """Build, mend the proof files that fail, build again, until nothing new fails."""
    args = parse_arguments()
    os.chdir(run("git", "rev-parse", "--show-toplevel").stdout.strip())
    since = args.since or run("git", "merge-base", "origin/main", "HEAD").stdout.strip() or "HEAD"
    tree = Tree(since)
    if tree.empty:
        print(f"no change of a program since {since[:10]}: nothing to learn from it (--since REV)", flush=True)
    seen, done, left = set(), [], []
    print("building ...", flush=True)
    while True:
        passed, failed, output = build(args.modules)
        new = [module for module in failed if module not in seen]
        seen.update(new)
        for module in new:
            if ".Proofs." not in module:
                print(f"{path(module)} does not build, and it is no proof page: yours", flush=True)
        new = [module for module in new if ".Proofs." in module]
        if not new:
            break
        print(f"{len(new)} files with broken proofs", flush=True)
        with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
            for mended, unmended in pool.map(lambda module: mend_file(tree, module, args.secs), new):
                done += mended
                left += unmended
                report(mended, unmended)
    if passed:
        # his gate: a warning is an error
        passed, failed, output = build(args.modules, "--wfail")
    if not passed and not left:
        print("\n".join(output.splitlines()[-20:]))
    for module in failed:
        if not any(x["file"] == path(module) for x in left):
            print(f"red     {path(module)}")
    if args.left:
        with open(args.left, "w") as handle:
            json.dump([x for x in left if "statement" in x], handle, ensure_ascii=False, indent=1)
    end = "lake build --wfail passes" if passed else "the build is red; files that import a red one were not reached"
    print(f"{len(done)} mended, {len(left)} left; {end}")
    sys.exit(0 if passed else 1)


if __name__ == "__main__":
    main()
