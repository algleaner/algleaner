#!/usr/bin/env python3
# Copyright 2023-2026 Per Kristian Lehre
# SPDX-License-Identifier: Apache-2.0

"""Validate an archived full-collection report against this checkout (no Lean/model calls)."""

import argparse
import hashlib
import json
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path, help='dated verification report directory')
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    directory = args.directory.resolve()
    report = json.loads((directory / 'verification.json').read_text())
    snapshot = json.loads((directory / 'source-snapshot.json').read_text())
    manifest = json.loads((root / 'runs/verification_manifest.json').read_text())
    expected = {e['path']: e for e in manifest['artifacts']}
    results = {r['file']: r for r in report['results']}
    assert len(results) == len(report['results']) == 27, 'Missing or duplicate results'
    assert set(results) == set(expected), 'Report does not cover the current manifest'
    for name, digest in snapshot['source_sha256'].items():
        path = root / name
        assert path.resolve().is_relative_to(root), f'Invalid source path: {name}'
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, f'Source changed: {name}'
    counts = {'VERIFIED': 0, 'EXPECTED_INCOMPLETE': 0, 'FAILED': 0}
    for name, result in results.items():
        entry = expected[name]
        status = 'VERIFIED' if entry['runtime_proof'] == 'proved' else 'EXPECTED_INCOMPLETE'
        assert result['status'] == status, f'Unexpected outcome: {name}'
        assert result['library'] == entry['library'], f'Wrong library: {name}'
        assert result['sha256'] == snapshot['source_sha256'][name], f'Wrong source digest: {name}'
        assert not result['reasons'], f'Check errors: {name}'
        targets = {entry['runtime_theorem']: entry['runtime_proof']}
        targets.update({name: 'proved' for name in entry.get('additional_theorems', [])})
        checks = {c['theorem']: c for c in result['checks']}
        assert set(checks) == set(targets), f'Unexpected theorem checks: {name}'
        for theorem, kind in targets.items():
            check = checks[theorem]
            assert check['expected'] == kind
            assert check['presence'] == ('absent' if kind == 'absent' else 'present')
            if kind == 'absent':
                assert check['axioms'] is None
            else:
                axioms = set(check['axioms'])
                allowed = set(manifest['allowed_axioms']) | ({'sorryAx'} if kind == 'admitted' else set())
                assert axioms <= allowed, f'Unexpected axioms: {name}, {theorem}'
                assert ('sorryAx' in axioms) == (kind == 'admitted')
        assert result['sorry_warnings'] == entry.get('sorry_warnings', 0)
        counts[result['status']] += 1
    assert counts == report['counts'] == {'VERIFIED': 19, 'EXPECTED_INCOMPLETE': 8, 'FAILED': 0}
    assert report['selected_artifacts'] == 27 and report['matches_expectations'] and report['ok']
    assert not report['all_verified'] and not report['operational_errors']
    cache_audit = json.loads((directory / report['build_cache_audit']).read_text())
    assert cache_audit['exit_code'] == 0 and not cache_audit['changed_modules']
    assert cache_audit['compiled_modules_before'] == cache_audit['compiled_modules_after']
    assert cache_audit['compiled_modules_before'], 'No compiled library modules audited'
    for line in (directory / 'SHA256SUMS').read_text().splitlines():
        expected_hash, name = line.split('  ', 1)
        path = directory / name
        assert path.resolve().is_relative_to(directory), f'Invalid report path: {name}'
        assert hashlib.sha256(path.read_bytes()).hexdigest() == expected_hash, f'Report file changed: {name}'
    print('OK: all 27 results match the manifest and the checked source files are unchanged.')
    print('19 VERIFIED; 8 EXPECTED_INCOMPLETE; 0 FAILED. Archived report hashes match.')


if __name__ == '__main__':
    main()
