#!/usr/bin/env python3
# Copyright 2023-2026 Per Kristian Lehre
# SPDX-License-Identifier: Apache-2.0

"""Check this discovery archive's integrity and internal consistency, without Lean or a model."""

import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--refresh-checksums', action='store_true',
                        help='rewrite SHA256SUMS after an intentional archive change')
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    checksum_file = root / 'SHA256SUMS'
    files = sorted(p for p in root.rglob('*') if p.is_file()
                   and p != checksum_file and '__pycache__' not in p.parts)
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    if args.refresh_checksums:
        checksum_file.write_text(''.join(f'{sha(p)}  {p.relative_to(root).as_posix()}\n' for p in files))
    recorded = {}
    for line in checksum_file.read_text().splitlines():
        expected, name = line.split('  ', 1)
        path = root / name
        assert path.resolve().is_relative_to(root), f'Invalid checksum path: {name}'
        assert path.is_file() and sha(path) == expected, f'Checksum mismatch: {name}'
        recorded[name] = expected
    assert set(recorded) == {p.relative_to(root).as_posix() for p in files}, 'File inventory differs'

    read = lambda name: json.loads((root / name).read_text())
    events = read('timeline.json')
    history = {r['inner_iteration']: r for r in read('metadata/history.json') if 'completion_level' in r}
    assert [e['round'] for e in events] == list(range(72))
    assert set(history) == set(range(72))
    for event in events:
        row = history[event['round']]
        log = (root / event['log']).read_text()
        header = re.match(r'STATUS: (PASS|FAIL)', log)[1]
        assert (header == 'PASS') == row['complete'] == (event['outcome'] == 'ACCEPTED')
        assert row['completion_level'] == event['stage_index']
        assert row['pass'] == event['historical_pass']
        assert log.splitlines()[event['response_line'] - 1] == '--- ASSISTANT ---'
    assert sum(e['outcome'] == 'ACCEPTED' for e in events) == 43
    assert sum(e['historical_pass'] != e['historical_complete'] for e in events) == 18
    backtracks = [(e['round'], e['next_stage']) for e in events if e['backtrack_after']]
    assert backtracks == [(10, '4'), (14, '3'), (22, '2'), (28, '1c'), (35, '1')]
    console = gzip.decompress((root / 'metadata/console.log.gz').read_bytes()).decode()
    for record in read('metadata/backtracks.json'):
        assert console.splitlines()[record['line'] - 1] == record['text']
    assert len(list((root / 'logs').glob('*.txt'))) == 81
    assert len(read('checkpoints/index.json')) == 29
    for entry in read('checkpoints/index.json'):
        data = json.loads(gzip.decompress((root / entry['file']).read_bytes()))
        assert data['inner']['inner_iteration'] - 1 == entry['last_round']
    assert len(list((root / 'metadata/media/table').glob('*.json'))) == 144
    for row in read('metadata/history.json'):
        for key, value in row.items():
            if key.endswith('.path') and isinstance(value, str) and value.startswith('media/'):
                assert (root / 'metadata' / value).is_file(), value
    for entry in read('source_inventory.json')['files']:
        assert sha(root / entry['export']) == entry['export_sha256'], entry['export']
    for name in ['README.md', 'timeline.md']:
        for destination in re.findall(r'\]\(([^)]+)\)', (root / name).read_text()):
            if destination.startswith(('https:', 'http:', '#')):
                continue
            target, _, fragment = destination.partition('#')
            path = root / target
            assert path.exists(), destination
            if fragment.startswith('L'):
                assert 1 <= int(fragment[1:]) <= len(path.read_text().splitlines()), destination
    comparison = read('metadata/final_source_comparison.json')
    final = root.parent / 'final.lean'
    assert sha(final) == comparison['release_sha256']
    report = read('verification.json')
    assert report['all_verified'] and report['ok']
    result = report['results'][0]
    assert result['sha256'] == sha(final) and result['status'] == 'VERIFIED'
    assert {c['theorem'] for c in result['checks']} == {'algorithm1_runtime', 'algorithm1_adaptiveness'}
    print(f'OK: {len(files)} file hashes; all 72 attempts; five backtracks; 29 checkpoints; 144 tables.')
    print('Outcomes agree with the source logs and history. Final proof hash matches the verified file.')


if __name__ == '__main__':
    main()
