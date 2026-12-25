#!/usr/bin/env python3
"""Check OPS.md against the dispatchers of the programs.

    scripts/ops_table.py           check; the counts of lines are not checked, they are old after every landing
    scripts/ops_table.py --write   correct the operations and the totals
    scripts/ops_table.py --lines   the same, and count the lines in OPS.md and AUDIT.md again: once per full build

Read from the code: the ops of each program, and whether the deployed handler is declared from the input on. That
means `dsl_entry` or `.entry`, with no code in front that unpacks accounts. A handler may read a byte of the
instruction to pick one of several declared entries. A declared handler has an older form if its type is one that
lean-svm#210 removes. The other columns of OPS.md are kept by hand.

--lines also writes the lines that a human has to read, for each source folder with only finished ops: the code that its
deployed programs import, and the promises in its Audit folder.
"""
from collections import Counter
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
DOC = ROOT / 'OPS.md'
PROGRAMS = {
    'Core': 'Core.Program', 'Insurance': 'InsuranceModule', 'Governance': 'GovernanceModule',
    'Incentives': 'IncentivesModule', 'Reward': 'Reward.Impl.Module',
    'OracleAdapter': 'Oracle.Impl.Adapter', 'EwmaOracle': 'EwmaOracle', 'PropAmm': 'PropAmm',
    'LimitBook': 'LimitBook'}
FOLDERS = {
    'Core': ['Core'], 'Insurance': ['Insurance'], 'Governance': ['Governance'], 'Incentives': ['Incentives'],
    'Reward': ['Reward'], 'Oracles': ['OracleAdapter', 'EwmaOracle'],
    'Matchers': ['PropAmm', 'LimitBook']}
# programs whose opcode table is not in the program's module
TABLES = {'Incentives': 'Incentives.Impl.Dispatch'}
ENTRY = re.compile(r'\bdsl_entry\b|\.(?:entry(?:Timed|Pda)?|createEntry|createAccountEntry|signedEntry)\b')
BY_HAND = re.compile(r'nextCursor|parseStrict|[uU]npack|Cursor\.fixed|requireNonDup|\bstoreU\d+|\.set_')
OLD = re.compile(r':\s*(?:\w+\.)*(?:VerifiedHandler(?:Ev|NEv|2)?|Verified(?:Cpi|Close|Create|Tail|Realloc|PostStage)\w*'
                 r'|BranchHandler\w+|CpiUpdate2?)(?![\w.])')
START = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private |noncomputable )*(?:def|abbrev|theorem|structure|namespace|end|open'
                   r'|instance|inductive|section|set_option|svm_\w+)\b[ \t]*(\S*)', re.M)
AUTO = re.compile(r'(?s)<!-- totals -->.*?<!-- end -->')
READ = re.compile(r'(?s)<!-- lines -->.*?<!-- end lines -->')
GUIDE = ROOT / 'AUDIT.md'
TABLE = re.compile(r'(?s)<!-- guide -->.*?<!-- end guide -->')
# the rows of the reader's guide: opcodes, words, promises (Core.Audit), code (Core.Impl); None: not in the program yet
ROWS = [
    ((0,), 'set up a DEX and its vault', 'InitDex', 'InitDex'),
    ((2,), 'create a market', 'CreateMarket', 'CreateMarket'),
    ((4,), "give a market its price", 'Cranks', 'NewPrice'),
    ((5,), 'open a portfolio', 'Cranks', 'NewPortfolio'),
    ((6, 8, 24), 'pay in: collateral, insurance, buffer', 'PayIn', 'Deposit'),
    ((7,), 'withdraw collateral', 'WithdrawCollateral', 'WithdrawCollateral'),
    ((9, 25), 'take out insurance or buffer', 'PotPayout', 'PotPayout'),
    ((10, 12), 'refresh a portfolio, close broke positions', 'Portfolio', 'PortfolioWalk PortfolioProgram'),
    ((11, 23), 'trade: two signers, or a matcher', 'TradeOp11 TradeOp23', 'Trade TradeWithMatcher'),
    ((15,), 'take a position over', 'Takeover', 'TakeoverProgram'),
    ((13,), 'clear a position that is dead, under its floor, or in a winding-down market', 'ClearPosition', 'ClearPosition'),
    ((14,), "start a market's wind-down", 'Cranks', 'StartWindDown'),
    ((16, 17), 'resolve a market, claim from it', 'Resolve', 'Resolve Claim'),
    ((19,), 'close a portfolio', 'OwnerOps', 'ClosePortfolio'),
    ((21,), 'claim a reward', 'ClaimReward', 'ClaimReward'),
    ((22,), 'name a matcher', 'OwnerOps', 'SetMatcher'),
    ((26,), 'close a market', 'OwnerOps', 'CloseMarket'),
]
# the pages of part 1 of the guide; every other promise file is found by import from these and from the rows
PAGES = ['Headline', 'Never', 'Exit']


def sources(module):
    """The module and all Percolator modules below it, without comments."""
    todo, seen = [module], {}
    while todo:
        name = todo.pop()
        path = ROOT / 'Percolator' / (name.replace('.', '/') + '.lean')
        if name in seen or not path.exists():
            continue
        text = path.read_text(encoding='utf-8')
        todo += re.findall(r'^(?:public )?import Percolator\.(\S+)', text, re.M)
        seen[name] = re.sub(r'--.*', '', re.sub(r'(?s)/-.*?-/', '', text))
    return seen


def definitions(files, module):
    """Bodies by short name. The program's own namespace goes before the others."""
    out, own, local, qualified = {}, {}, {}, {}
    for text in files.values():
        starts = list(START.finditer(text))
        spaces = []
        for i, m in enumerate(starts):
            if m[0].startswith('namespace'):
                spaces.append(m[1])
            elif m[0].startswith('end') and spaces and spaces[-1] == m[1]:
                spaces.pop()
            if re.search(r'\b(def|abbrev)\b', m[0]):
                stop = starts[i + 1].start() if i + 1 < len(starts) else len(text)
                mine = '.'.join(spaces).startswith('Percolator.' + module.split('.')[0])
                (own if mine else out).setdefault(m[1].split('.')[-1], []).append(text[m.end():stop])
                if spaces:          # `Deposit.insuranceEntry` and `PotPayout.insuranceEntry` are two
                    last = spaces[-1].split('.')[-1] + '.' + m[1].split('.')[-1]
                    qualified.setdefault(last, []).append(text[m.end():stop])
                if text is files.get(module):
                    local.setdefault(m[1].split('.')[-1], []).append(text[m.end():stop])
    return {**out, **own, **local, **qualified}


def rows_of(text, codes):
    """Pairs of opcode and handler, from an if-chain or a table."""
    pairs = re.findall(r'op == (\S+)\s+then\s+(\S+) input', text)
    if not pairs:
        pairs = re.findall(r'\(\(?(\d+|IxOp\.\w+)(?: : UInt8\))?, (?:\S*exactly \d+ )?([\w.]+)\)', text)
    return {int(op) if op.isdigit() else codes[op.split('.')[-1]]: h for op, h in pairs}


def declared(name, defs, depth=0):
    bodies = defs.get(name, [])
    if len(bodies) != 1:
        sys.exit(f'{name}: {len(bodies)} definitions, cannot tell which one is deployed')
    body = bodies[0]
    if BY_HAND.search(body) or depth > 3:
        return False
    if ENTRY.search(body):
        return True
    # a choice between entries: `(KIND, entry)` in a table, or a plain call
    calls = re.findall(r'\(\w+, (\w+)\)', body) or re.findall(r'\bexactly (?:\d+|[\w.]+\.count) ([a-z]\w*)', body) or re.findall(r':=\s*(?:do\s+)?(?:\w+\.)*(\w+) input\s*$', body)
    return bool(calls) and all(c in defs and declared(c, defs, depth + 1) for c in calls)


def older(name, defs, depth=0):
    """Does the handler, or one that it names, have a type of an older form?"""
    for text in defs.get(name, []):
        head = re.split(r':=|\bwhere\b', text, maxsplit=1)
        if OLD.search(head[0]):
            return True
        names = set(re.findall(r'\w+', head[-1])) - {name}
        if depth < 3 and 'SolanaM' in head[0] and any(older(n, defs, depth + 1) for n in names):
            return True
    return False


def from_code():
    layout = (ROOT / 'Percolator/Layout.lean').read_text(encoding='utf-8')
    codes = {m[1]: int(m[2]) for m in re.finditer(r'def (\w+)\s*: UInt8 := (\d+)', layout.split('namespace IxOp')[1])}
    out = {}
    for program, module in PROGRAMS.items():
        files = sources(module)
        defs = definitions(files, module)
        table = files[TABLES.get(program, module)]
        # a module with a `dispatch` of its own: only that table, not the ones its handlers choose by
        inner = re.search(r'(?ms)^def dispatch\b.*?(?=^def |^end )', table)
        if inner and rows_of(inner[0], codes):
            table = inner[0]
        for op, handler in rows_of(table, codes).items():
            parts = handler.split('.')
            handler = '.'.join(parts[-2:]) if len(parts) > 1 and '.'.join(parts[-2:]) in defs else parts[-1]
            if len(parts) > 2 and parts[-1] == 'entry' and '.'.join(parts[-2:]) not in defs:
                out[program, op] = 'yes'      # `name.entry`: the entry of a declared operation
                continue
            # ops with one declared `OfferCall`: a loop of calls with the same parts as a `Handler`
            call = ROOT / f'Percolator/Core/Impl/{parts[0]}.lean'
            if len(parts) == 2 and parts[1] == 'entry' and call.exists() and ': OfferCall ' in call.read_text():
                out[program, op] = 'yes, loop of calls'
                continue
            out[program, op] = declared(handler, defs) and ('yes, older form' if older(handler, defs) else 'yes')
    return out


def size(modules):
    return sum(len((ROOT / 'Percolator' / (m.replace('.', '/') + '.lean')).read_text(encoding='utf-8').splitlines())
               for m in modules)


def to_read():
    """For each folder: the modules of its programs' code, promises and proofs."""
    every = {'.'.join(f.relative_to(ROOT / 'Percolator').with_suffix('').parts)
             for f in (ROOT / 'Percolator').rglob('*.lean')}
    out = {}
    for folder, programs in FOLDERS.items():
        code = {f for p in programs for f in sources(PROGRAMS[p])
                if not re.search(r'\b(Audit|CrossAudit|Proofs|Verify)\b', f)}
        promises, proofs = ({f for f in every if re.match(rf'{folder}\.({part})\b', f)}
                            for part in ('Audit|CrossAudit', 'Proofs'))
        out[folder] = code, promises, proofs
    return out


def lines_table(done, ops):
    """`done` and `ops`: number of ops by program."""
    out = ['| Programs | Done | Code | Promises |', '|---|---:|---:|---:|']
    finished = []
    for folder, modules in to_read().items():
        full, of = (sum(n[p] for p in FOLDERS[folder]) for n in (done, ops))
        numbers = 'in transition | in transition'
        if full == of:
            numbers = f'{size(modules[0]):,} | {size(modules[1]):,}'
            finished.append(modules)
        out.append(f'| {", ".join(FOLDERS[folder])} | {full} of {of} | {numbers} |')
    if finished:
        code, promises, proofs = (size(set().union(*part)) for part in zip(*finished))
        out += [f'| **All finished** | | **{code:,}** | **{promises:,}** |', '',
                f'For comparison, their proofs, which nobody has to read: {proofs:,} lines.']
    else:
        out += ['', 'No program is finished yet, so there is no number yet.']
    return '<!-- lines -->\n' + '\n'.join(out) + '\n<!-- end lines -->'


def linked(module):
    path = 'Percolator/' + module.replace('.', '/') + '.lean'
    return f'[{module.split(".")[-1]}]({path}) {size([module]):,}'


def guide():
    """The table of the reader's guide and its totals, and what is wrong with it."""
    program = (ROOT / 'Percolator/Core/Program.lean').read_text(encoding='utf-8')
    codes = dict(re.findall(r'def (\w+)\s*: UInt8 := (\d+)', (ROOT / 'Percolator/Layout.lean').read_text(encoding='utf-8')))
    deployed = {int(codes[n]) for n in re.findall(r'^\s*\[?\(IxOp\.(\w+),', program, re.M)}
    listed = {op for ops, *_ in ROWS for op in ops}
    errors = [f'AUDIT.md: no row for opcode {op}' for op in sorted(deployed - listed)]
    errors += [f'AUDIT.md: the program has no opcode {op}' for op in sorted(listed - deployed)]
    out = ['| Operation | Promises, lines | Code, lines |', '|---|---|---|']
    for ops, words, audit, code in ROWS:
        name = f'{", ".join(map(str, ops))} {words}'.strip()
        cells = [', '.join(linked(folder + name) for name in names.split())
                 for folder, names in (('Core.Audit.', audit), ('Core.Impl.', code))]
        out.append(f'| {name} | {cells[0]} | {cells[1]} |')
    code = {m for m in sources('Core.Program') if not re.search(r'\b(Audit|Proofs|Verify)\b', m)}
    roots = PAGES + [a for _, _, names, _ in ROWS for a in names.split()]
    promises = {m for a in roots for m in sources('Core.Audit.' + a) if '.Audit.' in m}
    in_rows = {'Core.Audit.' + a for _, _, names, _ in ROWS for a in names.split()}
    in_rows |= {'Core.Impl.' + c for *_, names in ROWS for c in names.split()}
    pages = {'Core.Audit.' + a for a in PAGES}
    out += ['', 'The three pages of part 1: ' + ', '.join(linked(m) for m in sorted(pages)) + '.']
    in_rows |= pages
    for label, files in [('Shared code', code), ('Shared words of the promises', promises)]:
        out += ['', f'{label}: ' + ', '.join(linked(m) for m in sorted(files - in_rows)) + '.']
    out += ['', f'**In all: promises {size(promises):,} lines, code {size(code):,} lines, each file counted once.**']
    return '<!-- guide -->\n' + '\n'.join(out) + '\n<!-- end guide -->', errors


def main():
    code, text = from_code(), DOC.read_text(encoding='utf-8')
    lines, seen, done, old, half, errors = text.split('\n'), set(), Counter(), 0, 0, []
    declared_ops = Counter()
    for i, line in enumerate(lines):
        cells = [c.strip() for c in line.strip('|').split('|')]
        if not line.startswith('|') or not re.fullmatch(rf'({"|".join(PROGRAMS)}) \d+', cells[0]):
            continue
        program, op = cells[0].rsplit(' ', 1)
        key = program, int(op)
        if key in seen or key not in code:
            errors.append(f'{cells[0]}: twice in OPS.md, or not in the program')
            continue
        seen.add(key)
        now = code[key] or ('no' if cells[2].startswith('yes') else cells[2])
        if now != cells[2]:
            errors.append(f'{cells[0]}: OPS.md says "{cells[2]}", the code says "{now}"')
            cells[2] = now
            lines[i] = '| ' + ' | '.join(cells) + ' |'
        counts = cells[3] != 'in main' and not cells[4].startswith('not')  # green, and no second handler beside it
        done[program] += now in ('yes', 'yes, loop of calls') and counts
        declared_ops[program] += now in ('yes', 'yes, loop of calls')
        old += now == 'yes, older form' and counts
        half += now == 'accounts by hand' and counts
    full = sum(done.values())
    errors += [f'{p} {op}: missing in OPS.md' for p, op in sorted(set(code) - seen)]
    totals = (f'<!-- totals -->\n**{full} of {len(code)} operations are done.**\n'
              f'{old} more are declared from the input on, but in an older handler form.\n'
              f'{half} more run a declared handler that still gets its accounts from code by hand.\n<!-- end -->')
    new = AUTO.sub(lambda _: totals, '\n'.join(lines))
    table, wrong = guide()
    errors += wrong
    count = '--lines' in sys.argv
    write = count or '--write' in sys.argv
    if not write and new != '\n'.join(lines):
        errors.append('the totals in OPS.md are old')
    if count:
        read = lines_table(declared_ops, Counter(p for p, _ in code))
        new = READ.sub(lambda _: read, new)
        GUIDE.write_text(TABLE.sub(lambda _: table, GUIDE.read_text(encoding='utf-8')), encoding='utf-8')
    if write:
        DOC.write_text(new, encoding='utf-8')
    print('\n'.join(errors) or f'OPS.md OK: {full} done, {old} in an older form, {half} accounts by hand, '
          f'{len(code)} ops')
    return bool(errors) and not write


if __name__ == '__main__':
    sys.exit(main())
