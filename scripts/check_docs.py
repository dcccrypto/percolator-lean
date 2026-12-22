#!/usr/bin/env python3
"""Check root Markdown source anchors, compiler pins, and wording (stdlib only).

Run from any directory: python3 /path/to/repo/scripts/check_docs.py
Lean namespace prefixes in labels are allowed to be implicit in declarations.
"""
import json
from bisect import bisect_right
from pathlib import Path
import re
import sys
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
INLINE = re.compile(r'\[([^\]\n]*)\]\(\s*<?([^\s<>]+?)>?(?:\s+"[^"\n]*")?\s*\)')
LABEL = r'(?:[^\[\]\\]|\\.)'
MARKER = r'(?:[-*+]|\d+[.)])'
# Optional blockquote / list-item prefixes; the destination may follow after at most one newline.
REFERENCE = re.compile(r'^ {0,3}(?:(?:>|' + MARKER + r'(?=[ \t]))[ \t]*)*\[(' + LABEL
                       + r'+)\]:[ \t]*(?:\r?\n[ \t]*)?<?([^\s<>]+)>?'
                       + r'''(?:[ \t]+(?:"[^"\n]*"|'[^'\n]*'|\([^)\n]*\)))?[ \t]*$''', re.M)
# [text][ref], [text][] and [text]; definitions are excluded by span, not by a trailing ':'.
USAGE = re.compile(r'(?<![!\\])\[(' + LABEL + r'+)\](?:\[(' + LABEL + r'*)\]|(?!\())')
FENCE_OPEN = re.compile(r'^[ \t]*(?:(?:>|' + MARKER + r'(?=[ \t]))[ \t]*)*(`{3,}|~{3,})(.*)$')
FENCE_CLOSE = re.compile(r'^[ \t]*(?:(?:>|' + MARKER + r'(?=[ \t]))[ \t]*)*(`{3,}|~{3,})[ \t]*$')
LIST_ITEM = re.compile(r'^(?:[ \t]*>[ \t]*)*[ \t]*(?:[-*+]|\d+[.)])(?:[ \t]|$)')
QUOTE = re.compile(r'^(?:[ \t]*>)*')
TABLE_SEP = re.compile(r'^[ \t]*\|?[ \t]*:?-+:?[ \t]*(?:\|[ \t]*:?-+:?[ \t]*)*\|?[ \t]*$')
ANCHOR = re.compile(r'^(.*?)#L(\d+)(?:-L?(\d+))?$')
# 0x-prefixed literals never match: the digits after 'x' are preceded by a word character.
SHA = re.compile(r'(?<![\w])[0-9a-fA-F]{7,40}(?![\w])')
IDENTIFIER = re.compile(r"^[A-Za-z_\u0080-\uffff][\w.'\u0080-\uffff]*$")
DECLARATION = re.compile(
    r"^\s*(?:@\[.*?\]\s*)?(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*"
    r"(?:theorem|def|structure|inductive|abbrev|opaque|axiom|svm_struct|audit_alias|story_theorem)"
    r"\s+([\w.']+)")
CERT_BOUNDARY_DOCS = frozenset({'README.md', 'INVARIANTS.md', 'PROOFS.md', 'AUDIT_CORE.md'})
CERT_HEADING = re.compile(r'^#{2,4}\s+.*Certification & TCB Boundary\b', re.M)
CERT_SYMBOLS = ('StrictElfArtifact', 'ProgramMachine')
CERT_TARGETS = (
    'Core', 'PercolatorVault', 'InsuranceModule', 'RewardModule',
    'GovernanceModule', 'IncentivesModule', 'OracleAdapter', 'OracleAmmMatcher',
    'EwmaOracle', 'Matcher', 'LimitMatcher', 'EvilMatcher',
)


def check_cert_boundary(doc_name, masked, errors):
    """Ensure Certification & TCB Boundary heading, key TCB symbols, and 12 targets do not drift."""
    if doc_name not in CERT_BOUNDARY_DOCS:
        return
    if not CERT_HEADING.search(masked):
        errors.append(f'{doc_name}:1: missing `Certification & TCB Boundary` heading')
    for sym in CERT_SYMBOLS:
        if sym not in masked:
            errors.append(f'{doc_name}:1: missing `{sym}` in Certification & TCB Boundary')
    for target in CERT_TARGETS:
        if not re.search(rf'\b{re.escape(target)}\b', masked):
            errors.append(f'{doc_name}:1: missing certified target `{target}`')


def pinned_sha():
    # Parse Lake's [[require]] tables on Python 3.10 as well as newer Python.
    # Only the name/rev string fields are needed; json decodes TOML basic strings.
    config = (ROOT / 'lakefile.toml').read_text(encoding='utf-8')
    pins = []
    for table in re.split(r'^\s*\[\[require\]\]\s*(?:#.*)?$', config, flags=re.M)[1:]:
        table = re.split(r'^\s*\[', table, maxsplit=1, flags=re.M)[0]
        fields = dict((m[1], json.loads(m[2])) for m in re.finditer(
            r'^\s*(name|rev)\s*=\s*("(?:[^"\\]|\\.)*")\s*(?:#.*)?$', table, re.M))
        if fields.get('name') == 'lean-svm':
            pins.append(fields.get('rev'))
    packages = json.loads((ROOT / 'lake-manifest.json').read_text(encoding='utf-8'))['packages']
    manifest = [p['rev'] for p in packages if p['name'].strip('«»') == 'lean-svm']
    if len(pins) != 1 or len(manifest) != 1:
        raise ValueError('expected one lean-svm pin in each Lake file')
    if pins != manifest or not re.fullmatch(r'[0-9a-f]{40}', pins[0] or ''):
        raise ValueError(f'Lake lean-svm pin mismatch: {pins} vs {manifest}')
    return pins[0]


def normalize_label(label):
    label = re.sub(r'\n(?:[ \t]*>[ \t]*)+', '\n', label)
    return re.sub(r'\s+', ' ', label.strip()).casefold()


def blank_in(label):
    """True if a multiline label spans a blank line (paragraph break or masked fence)."""
    return bool(re.search(r'\n[ \t\r>]*\n', label))


def mask_code_spans(text):
    """Blank top-level inline code spans (outside [...]), keeping offsets and newlines."""
    out, i, depth = list(text), 0, 0
    while i < len(text):
        c = text[i]
        if c == '\\':
            i += 2
            continue
        if c == '\n' and re.match(r'[ \t]*\n', text[i + 1:]):
            depth = 0
        elif c == '[':
            depth += 1
        elif c == ']':
            depth = max(depth - 1, 0)
        elif c == '`':
            run = re.compile(r'`+').match(text, i)
            n, end = len(run[0]), run.end()
            para = re.search(r'\n[ \t]*\n', text[end:])
            limit = end + para.start() if para else len(text)
            if depth == 0:
                close = next((m for m in re.finditer(r'(?<!`)`+(?!`)', text[end:limit])
                              if len(m[0]) == n), None)
                if close:
                    for k in range(i, end + close.end()):
                        if text[k] not in '\r\n':
                            out[k] = ' '
                    i = end + close.end()
                    continue
            i = end
            continue
        i += 1
    return ''.join(out)


def mask_fences(source):
    """Blank fenced code blocks (CommonMark char/length matching), keeping offsets and newlines."""
    out, fence = [], None
    for line in source.splitlines(keepends=True):
        text = line.rstrip('\r\n')
        blank = False
        if fence and QUOTE.match(text)[0].count('>') < fence[2]:
            fence = None  # the blockquote ended, and with it the fence
        if fence is None:
            m = FENCE_OPEN.match(text)
            if m and not (m[1][0] == '`' and '`' in m[2]):
                pre = text[:m.start(1)]
                has_list = bool(LIST_ITEM.match(pre))
                fence, blank = (m[1][0], len(m[1]), pre.count('>'), has_list), True
        else:
            blank = True
            m = FENCE_CLOSE.match(text)
            if m and m[1][0] == fence[0] and len(m[1]) >= fence[1]:
                prefix = text[:m.start(1)]
                tail = prefix[prefix.rfind('>') + 1:]
                ok_prefix = (not tail.strip() and len(tail.expandtabs(4)) < 4) if not fence[3] else True
                if prefix.count('>') == fence[2] and ok_prefix:
                    fence = None
        out.append(re.sub(r'[^\r\n]', ' ', line) if blank else line)
    return ''.join(out)


def columns(row):
    cells = re.split(r'(?<!\\)\|', row.strip())
    if row.strip().startswith('|'):
        cells = cells[1:]
    if row.strip().endswith('|') and not row.strip().endswith('\\|') and cells:
        cells = cells[:-1]
    return len(cells)


def sha_contexts(masked):
    """Return (line_starts, line_to_segment, segments): blank-line paragraphs, list items, table rows."""
    lines = masked.splitlines(keepends=True)
    starts, pos = [], 0
    for line in lines:
        starts.append(pos)
        pos += len(line)
    seg_of, segments, cur, in_table, sep_idx, table_q = [], [], None, False, -1, 0

    def new_segment(i):
        segments.append([starts[i], starts[i] + len(lines[i])])
        return len(segments) - 1

    for i, line in enumerate(lines):
        text = line.rstrip('\r\n')
        qdepth = QUOTE.match(text)[0].count('>')
        body = QUOTE.sub('', text)
        if not body.strip():
            in_table, cur = False, None
            seg_of.append(None)
            continue
        if in_table and i != sep_idx and (
                LIST_ITEM.match(text) or qdepth != table_q
                or re.match(r'^[ \t]*#{1,6}(?:[ \t]|$)', body)):
            in_table = False
        if in_table:
            seg_of.append(new_segment(i))
            cur = None
            continue
        head = re.sub(r'^[ \t]*(?:[-*+]|\d+[.)])[ \t]+', '', body)
        if i + 1 < len(lines) and '|' in head:
            nxt = QUOTE.sub('', lines[i + 1].rstrip('\r\n'))
            if '|' in nxt and TABLE_SEP.match(nxt) and columns(head) == columns(nxt):
                in_table, sep_idx, table_q, cur = True, i + 1, qdepth, None
                seg_of.append(new_segment(i))
                continue
        if cur is None or LIST_ITEM.match(text):
            cur = new_segment(i)
        else:
            segments[cur][1] = starts[i] + len(line)
        seg_of.append(cur)
    return starts, seg_of, segments


def main():
    errors = []
    counts = dict(anchors=0, sha=0, oob=0, identifiers=0, drift=0)
    try:
        pin = pinned_sha()
    except (OSError, ValueError, KeyError) as exc:
        print(f'ERROR: {exc}')
        return 1
    cache = {}
    docs = sorted(ROOT.glob('*.md'))
    for doc in docs:
        source = doc.read_text(encoding='utf-8')

        def report(offset, message):
            line = source.count('\n', 0, offset) + 1
            errors.append(f'{doc.name}:{line}: {message}')

        forbidden = re.compile(r'\b' + 'r' + r'ug(?:ged|-free)?\b', re.I)
        for match in forbidden.finditer(source):
            report(match.start(), 'forbidden wording')
        # Catch unescaped `|` inside backticks on GFM table rows (breaks GitHub table columns).
        pos = 0
        for row in source.splitlines(keepends=True):
            if row.lstrip().startswith('|'):
                for tick in re.finditer(r'`([^`\n]+)`', row):
                    if re.search(r'(?<!\\)\|', tick.group(1)):
                        report(pos + tick.start(), f'unescaped pipe in table code span: `{tick.group(1)}`')
            pos += len(row)
        masked = mask_fences(source)
        check_cert_boundary(doc.name, masked, errors)
        # Include wrapped prose and table entries, without treating unrelated
        # projects' revisions or hexadecimal constants as compiler pins.
        starts, seg_of, segments = sha_contexts(masked)
        for match in SHA.finditer(masked):
            idx = seg_of[bisect_right(starts, match.start()) - 1]
            if idx is None or 'lean-svm' not in masked[slice(*segments[idx])]:
                continue
            counts['sha'] += 1
            if match[0].lower() != pin[:len(match[0])]:
                counts['drift'] += 1
                report(match.start(), f'SHA drift: {match[0]} (expected {pin[:len(match[0])]})')

        def check_link(offset, label, url, primary, check_label=True):
            # primary: structural checks (counted/reported once, on the link or definition).
            # check_label: identifier/embedded-anchor checks against the given label text.
            def fail(message):
                if primary:
                    report(offset, message)
                return False
            if urlsplit(url).scheme or url.startswith('//'):
                return
            anchor = ANCHOR.fullmatch(url)
            if not anchor:
                if '#L' in url:
                    fail(f'malformed line anchor: {url}')
                return
            if primary:
                counts['anchors'] += 1
            path, first, last = anchor.groups()
            first, last = int(first), int(last or first)
            target = doc.parent / unquote(path)
            if not target.is_file():
                fail(f'missing target: {path}')
                return
            if target not in cache:
                cache[target] = target.read_text(encoding='utf-8').splitlines()
            lines = cache[target]
            if not 1 <= first <= last <= len(lines):
                if primary:
                    counts['oob'] += 1
                fail(f'OOB anchor: {url} ({len(lines)} lines)')
                return
            if not check_label:
                return
            for embedded in re.finditer(r'#L(\d+)(?:-L?(\d+))?', label):
                if int(embedded[1]) != first or (embedded[2] and int(embedded[2]) != last):
                    counts['identifiers'] += 1
                    report(offset, f'label anchor differs from URL: {label} -> {url}')
            for filename in re.findall(r'([\w.-]+\.\w+)#L\d+', label):
                if filename != target.name:
                    counts['identifiers'] += 1
                    report(offset, f'label filename {filename} differs from {target.name}')
            window = lines[max(0, first - 2):min(len(lines), first + 1)]
            declarations = [m[1] for line in window if (m := DECLARATION.match(line))]
            for identifier in re.findall(r'`([^`]+)`', label):
                if not IDENTIFIER.fullmatch(identifier):
                    continue
                # Qualified names are written unqualified inside namespaces.
                present = any(identifier == name or identifier.endswith('.' + name)
                              for name in declarations)
                if not present:
                    counts['identifiers'] += 1
                    report(offset, f'identifier {identifier!r} absent at {url} (±1 line)')
            if re.search(r'\.\w+#L\d+', label) and not declarations:
                counts['identifiers'] += 1
                report(offset, f'filename anchor is not at a declaration: {url}')

        # Reference definitions cannot interrupt an open paragraph (GFM §4.7).
        all_defs = []
        for d in REFERENCE.finditer(masked):
            if blank_in(d[1]):
                continue
            prev_end = d.start()
            if prev_end > 0:
                nl = masked.rfind('\n', 0, prev_end - 1)
                prev_line = QUOTE.sub('', masked[nl + 1:prev_end].rstrip('\r\n'))
                prev_is_def = bool(all_defs and all_defs[-1].end() >= nl + 1)
                if prev_line.strip() and not prev_is_def and not re.match(
                        r'^[ \t]*(?:#{1,6}(?:[ \t]|$)|(?:[-*+]|\d+[.)])(?:[ \t]|$))', prev_line):
                    continue
            all_defs.append(d)
        def_spans = [d.span() for d in all_defs]
        ref_defs, defs = {}, []
        for d in all_defs:
            key = normalize_label(d[1])
            if key not in ref_defs:  # first definition wins; shadowed ones are never checked
                ref_defs[key] = d[2]
                defs.append(d)
        scan = mask_code_spans(masked)
        used = set()
        candidates = []
        for u in USAGE.finditer(scan):
            if blank_in(u[1]) or blank_in(u[2] or '') or any(
                    lo <= u.start() < hi for lo, hi in def_spans):
                continue
            key = normalize_label(u[2] if u[2] and u[2].strip() else u[1])
            if key in ref_defs:
                candidates.append((u, key))
        # Exclude inline-like text inside definition titles, and let resolved references win.
        inlines = [m for m in INLINE.finditer(scan)
                   if not any(lo <= m.start() < hi for lo, hi in def_spans)
                   and not any(u.start() < m.start() < u.end() for u, _ in candidates)]
        usages = []
        for u, key in candidates:
            if not any(m.start() <= u.start() < m.end() for m in inlines):
                used.add(key)
                usages.append((u.start(), u[1], ref_defs[key]))
        for match in inlines:
            check_link(match.start(), match[1], match[2], True)
        for d in defs:
            check_link(d.start(), d[1], d[2], True, normalize_label(d[1]) not in used)
        for offset, text, url in usages:
            check_link(offset, text, url, False)
    for error in errors:
        print('ERROR: ' + error)
    status = 'OK' if not errors else 'FAIL'
    print(f"TOTAL_ANCHORS={counts['anchors']} {status}, SHA={pin} {status} "
          f"(SHA_REFERENCES={counts['sha']}, MARKDOWN_FILES={len(docs)})")
    print(f"ERRORS={len(errors)}, OOB_ANCHORS={counts['oob']}, "
          f"MISMATCHED_IDENTIFIERS={counts['identifiers']}, SHA_DRIFT={counts['drift']}")
    return int(bool(errors))


if __name__ == '__main__':
    sys.exit(main())
