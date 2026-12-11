#!/usr/bin/env python3
"""Refresh marked theorem numbers from LaTeX's compiled label table."""

import argparse
from pathlib import Path
import re
import sys

REPO = Path(__file__).resolve().parents[2]
LEAN = REPO / 'lean'
REFERENCE = re.compile(r'Theorem ([A-Za-z0-9]+(?:\.[A-Za-z0-9]+)*) (\[paper:([^\]\n]+)\])')
LABEL = re.compile(r'\\newlabel\{([^{}]+)\}\{\{([A-Za-z0-9]+(?:\.[A-Za-z0-9]+)*)\}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--aux', type=Path, help='Compiled ms.aux (defaults to the newest local copy).')
    parser.add_argument('--check', action='store_true', help='Report stale references without editing.')
    args = parser.parse_args()
    aux = args.aux
    if aux is None:
        candidates = [p for p in (REPO / 'build/ms.aux', REPO / 'ms.aux') if p.is_file()]
        if not candidates:
            parser.error('Compile ms.tex first, or supply --aux /path/to/ms.aux.')
        aux = max(candidates, key=lambda p: p.stat().st_mtime)
    if not aux.is_file():
        parser.error(f'No label table at {aux}. Compile ms.tex first.')
    labels = dict(LABEL.findall(aux.read_text()))
    files = [LEAN / 'Audit.lean', LEAN / 'README.md', *sorted((LEAN / 'SequentialEvaluation').rglob('*.lean'))]
    changes = []
    references = 0
    missing = set()
    for path in files:
        original = path.read_text()

        def replace(match):
            nonlocal references
            references += 1
            number, marker, label = match.groups()
            if label not in labels:
                missing.add(label)
                return match.group(0)
            return f'Theorem {labels[label]} {marker}'

        updated = REFERENCE.sub(replace, original)
        if original != updated:
            changes.append((path, updated))
    if missing:
        parser.error(f'Missing labels in {aux}: {", ".join(sorted(missing))}')
    if not references:
        parser.error('No marked paper references found.')
    if args.check:
        if changes:
            for path, _ in changes:
                print(f'Stale theorem numbers: {path.relative_to(REPO)}', file=sys.stderr)
            return 1
        print(f'Checked {references} paper references against {aux}.')
        return 0
    for path, updated in changes:
        path.write_text(updated)
        print(f'Updated theorem numbers: {path.relative_to(REPO)}')
    print(f'Synchronized {references} paper references against {aux}.')
    return 0


if __name__ == '__main__':
    sys.exit(main())
