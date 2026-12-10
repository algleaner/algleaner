#!/usr/bin/env python3
# Copyright 2023-2026 Per Kristian Lehre
# SPDX-License-Identifier: Apache-2.0

"""Reconstruct this record from the author's local run archive, without model calls.

Usage: python reconstruct.py /path/to/goedel
Requires PyYAML and the archive's wandb 0.23.1 to decode its local .wandb file.
Reading the finished record and running verify_record.py need neither package.
The original source files are never modified. Pickle globals are never loaded.
"""

import argparse
import gzip
import hashlib
import io
import json
from pathlib import Path
import pickle
import re

RUN = 'misty-dawn-741'
RUN_DIR = 'run-20260913_130315-5ogh2qg8'
STAGES = ['0', '1', '1c', '2', '3', '4', '5', '6', '7', '7a', '7b', '8',
          '9a', '9b', '9c', '9d', '9e', '9f', '10a', '10b', '10c', '10d',
          '10e', '10f', '10g', '10h', '10i', '10j']


class DataOnlyUnpickler(pickle.Unpickler):
    def find_class(self, module, name):
        raise ValueError(f'Checkpoint object loading is disabled: {module}.{name}')


def digest(data):
    return hashlib.sha256(data).hexdigest()


def sections(text):
    matches = list(re.finditer(r'^={60} ([^\n]+)\n', text, re.M))
    return {m[1]: text[m.end():matches[i + 1].start() if i + 1 < len(matches) else len(text)]
            for i, m in enumerate(matches)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('workspace', type=Path)
    args = parser.parse_args()
    workspace = args.workspace.resolve()
    output = Path(__file__).resolve().parent
    source_logs = workspace / 'goedelec/prompt_logs' / RUN
    source_checkpoints = workspace / 'goedelec/checkpoints' / RUN
    wandb_dir = workspace / 'goedelec/wandb' / RUN_DIR
    inventory = []

    def clean(text):
        text = text.replace(str(workspace), '<WORKSPACE>')
        text = re.sub(r'/Users/[^/\s]+|/home/[^/\s]+', '<HOME>', text)
        text = re.sub(r'/var/folders/[^\s\"\x27]+', '<TEMP_PATH>', text)
        text = re.sub(r'[\w.+-]+@[\w.-]+\.[A-Za-z]{2,}', '<EMAIL>', text)
        return re.sub(r'\bjob \d+\b', 'job <anon>', text)

    def clean_data(value):
        if isinstance(value, str):
            return clean(value)
        if isinstance(value, dict):
            return {clean(k) if isinstance(k, str) else k: clean_data(v) for k, v in value.items()}
        if isinstance(value, (list, tuple)):
            return [clean_data(v) for v in value]
        return value

    def write(name, data, source=None, operation='redacted text copy'):
        if isinstance(data, str):
            data = data.encode('utf-8')
        path = output / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        if source is not None:
            original = source.read_bytes()
            inventory.append({'source': source.relative_to(workspace).as_posix(),
                              'source_sha256': digest(original), 'source_bytes': len(original),
                              'export': name, 'export_sha256': digest(data),
                              'export_bytes': len(data), 'transformation': operation})

    def write_json(name, data, source=None, operation='redacted JSON export'):
        text = json.dumps(clean_data(data), ensure_ascii=False, indent=2) + '\n'
        write(name, gzip.compress(text.encode(), mtime=0) if name.endswith('.gz') else text,
              source, operation)

    # Decode history locally. No API, credentials, network request, or wandb.init is used.
    from wandb.sdk.internal.datastore import DataStore
    from wandb.proto import wandb_internal_pb2
    store = DataStore()
    binary_history = wandb_dir / 'run-5ogh2qg8.wandb'
    store.open_for_scan(str(binary_history))
    history = []
    while (raw := store.scan_data()) is not None:
        record = wandb_internal_pb2.Record()
        record.ParseFromString(raw)
        if record.WhichOneof('record_type') == 'history':
            history.append({'.'.join(x.nested_key) if x.nested_key else x.key:
                            json.loads(x.value_json) for x in record.history.item})
    write_json('metadata/history.json', history, binary_history,
               'all history records decoded from the local W&B event file; telemetry excluded')
    attempts = [r for r in history if 'completion_level' in r]
    assert [r['inner_iteration'] for r in attempts] == list(range(72))

    checkpoints = {}
    checkpoint_index = []
    for source in sorted(source_checkpoints.glob('*.pkl.gz')):
        value = DataOnlyUnpickler(io.BytesIO(gzip.decompress(source.read_bytes()))).load()
        checkpoints[source.name] = value
        destination = 'checkpoints/' + source.name.replace('.pkl.gz', '.json.gz')
        write_json(destination, value, source,
                   'data-only pickle decoding to gzip JSON; tuples become arrays; private paths redacted')
        checkpoint_index.append({'file': destination, 'original_name': source.name,
                                 'saved_at': value['saved_at'], 'reasons': value['reasons'],
                                 'current_stage_index': value['current_level'],
                                 'last_round': value['inner']['inner_iteration'] - 1,
                                 'last_check_complete': (value['inner']['result'] or {}).get('compilation_result', {}).get('complete')})
    assert len(checkpoints) == 29
    write_json('checkpoints/index.json', checkpoint_index)
    last = checkpoints['latest.pkl.gz']
    pipeline = last['meta']['pipeline_content']
    headers = re.findall(r'/\- @stage\s*\n(.*?)\-/', pipeline, re.S)
    names = [re.search(r'^name:\s*(.+)', header, re.M)[1] for header in headers]
    assert len(names) == 28
    write('inputs/pipeline_as_used.lean', clean(pipeline), source_checkpoints / 'latest.pkl.gz',
          'exact embedded pipeline_content from the final checkpoint, with path/comment redactions')
    card = output.parent / 'problem_card_as_used.lean'
    write('inputs/problem_card_as_used.lean', card.read_bytes(), card, 'unchanged existing release card')

    logs = {}
    for source in sorted(source_logs.glob('*.txt')):
        exported = clean(source.read_text())
        write('logs/' + source.name, exported, source)
        m = re.fullmatch(r'r(\d+)_c(\d+)_(pass|fail)\.txt', source.name)
        if m:
            logs[int(m[1])] = (source.name, int(m[2]), m[3] == 'pass', exported)
    assert len(logs) == 72
    events = []
    for i, row in enumerate(attempts):
        filename, correction, accepted, text = logs[i]
        assert accepted == row['complete'], (i, filename)
        level = row['completion_level']
        parts = sections(text)
        conv = parts['CONVERSATION']
        response = re.split(r'^--- (?:USER|ASSISTANT|SYSTEM) ---\s*\n', conv, flags=re.M)[-1].strip()
        event = {'round': i, 'plot_round': i + 1, 'stage_index': level,
                 'stage': STAGES[level], 'stage_name': names[level],
                 'kind': 'PROSE' if 'type=PROSE' in text.splitlines()[0] else 'FORMAL',
                 'outcome': 'ACCEPTED' if accepted else 'REJECTED',
                 'historical_complete': row['complete'], 'historical_pass': row['pass'],
                 'correction': correction, 'timestamp': row['_timestamp'],
                 'elapsed_seconds': round(row['_timestamp'] - attempts[0]['_timestamp'], 3),
                 'log': 'logs/' + filename,
                 'response_line': text[:text.index(conv)].count('\n') +
                                  conv[:conv.rfind('--- ASSISTANT ---')].count('\n') + 1,
                 'next_stage': STAGES[attempts[i + 1]['completion_level']] if i < 71 else None,
                 'backtrack_after': i < 71 and attempts[i + 1]['completion_level'] < level}
        events.append(event)
        if i in {0, 2, 8, 36, 42, 48, 58, 71}:
            write(f'excerpts/r{i:03d}-response.md', response + '\n', source_logs / filename,
                  'last assistant response extracted from the conversation section; redacted')
        if i in {2, 8, 36, 42, 71}:
            write(f'snapshots/r{i:03d}-checked.lean', parts['CODE TO LEAN'].strip() + '\n',
                  source_logs / filename, 'CODE TO LEAN section extracted; redacted')
    assert sum(e['backtrack_after'] for e in events) == 5
    assert sum(e['historical_pass'] != e['historical_complete'] for e in events) == 18
    write_json('timeline.json', events)

    # Retain every logged table; history references remain resolvable below metadata/.
    for source in sorted((wandb_dir / 'files/media').rglob('*.json')):
        name = 'metadata/' + source.relative_to(wandb_dir / 'files').as_posix()
        write_json(name, json.loads(source.read_text()), source)
    console_source = wandb_dir / 'files/output.log'
    console = clean(console_source.read_text())
    write('metadata/console.log.gz', gzip.compress(console.encode(), mtime=0), console_source,
          'complete console transcript; private paths and job labels redacted; gzip compressed')
    backtracks = [{'line': i, 'text': line} for i, line in enumerate(console.splitlines(), 1)
                  if line.startswith('Backtracking from problem ')]
    assert len(backtracks) == 5
    write_json('metadata/backtracks.json', backtracks)

    import yaml
    source = wandb_dir / 'files/config.yaml'
    config = yaml.safe_load(source.read_text())
    config = {k: v['value'] for k, v in config.items() if k != '_wandb'}
    write_json('metadata/config.json', config, source, 'run configuration; W&B machine/account block excluded')
    source = wandb_dir / 'files/wandb-metadata.json'
    metadata = json.loads(source.read_text())
    allowed = {'os', 'python', 'startedAt', 'args', 'codePath', 'git', 'cpu_count', 'cpu_count_logical'}
    write_json('metadata/environment.json', {k: v for k, v in metadata.items() if k in allowed}, source,
               'environment subset; host, email, disk utilisation, account IDs and absolute executable paths excluded')
    for name in ('wandb-summary.json', 'requirements.txt'):
        source = wandb_dir / 'files' / name
        write('metadata/' + name, clean(source.read_text()), source)
    write_json('metadata/checkpoint_launch.json', {'argv': last['meta']['argv'],
               'args_dict': last['meta']['args_dict'], 'leanec4_rev': last['meta']['leanec4_rev'],
               'inner_luby_unit': last['inner']['luby_unit']}, source_checkpoints / 'latest.pkl.gz',
               'launch configuration and effective inner retry unit from final checkpoint')

    original_final = workspace / 'goedel_paper_v2/generated_proofs/bandwidth_vertex_cover_fable51/final_pipeline_output.lean'
    write('snapshots/original_consolidated.lean', clean(original_final.read_text()), original_final)
    release_final = output.parent / 'final.lean'
    original, released = clean(original_final.read_text()), release_final.read_text()
    imports = lambda s: [line for line in s.splitlines() if line.startswith('import ')]
    body = lambda s: [line for line in s.splitlines() if line.strip() and not line.startswith('import ')]
    assert imports(original) == imports(released) and body(original) == body(released)
    write_json('metadata/final_source_comparison.json', {
        'original': 'snapshots/original_consolidated.lean', 'released': '../final.lean',
        'release_sha256': digest(release_final.read_bytes()), 'same_import_sequence': True,
        'same_remaining_nonblank_lines_after_comment_redactions': True,
        'changes': ['imports moved to the top', 'blank lines adjusted', 'two job identifiers in comments anonymised']})

    # A readable index; original round numbers are kept, with the paper's one-based numbers alongside.
    lines = ['# All 72 pipeline attempts', '',
             'Rounds are zero-based as in the log filenames. The paper figure numbers them from 1.',
             '`ACCEPTED` means the historical pipeline accepted this attempt; prose stages are not Lean proofs.',
             'The outcome agrees with the log header and the historical `complete` field in every row.', '',
             '| Round (figure) | Stage | Outcome | Correction | Event | Evidence |',
             '|---:|---|---|---:|---|---|']
    for e in events:
        detail = f"Backtrack to {e['next_stage']}" if e['backtrack_after'] else ''
        if e['historical_pass'] != e['historical_complete']:
            detail += ('; ' if detail else '') + '`pass=true`, `complete=false`'
        if e['round'] == 36:
            detail = 'Revised interleaved design'
        if e['round'] == 42:
            detail = 'Adaptiveness accepted'
        if e['round'] == 71:
            detail = 'Final runtime theorem accepted'
        lines.append(f"| {e['round']} ({e['plot_round']}) | {e['stage']}: {e['stage_name']} | {e['outcome']} | "
                     f"{e['correction']} | {detail} | [full log]({e['log']}) · "
                     f"[response]({e['log']}#L{e['response_line']}) |")
    write('timeline.md', '\n'.join(lines) + '\n')
    write_json('source_inventory.json', {'schema_version': 1, 'run': RUN,
               'redactions': ['workspace/home/temp paths', 'email addresses', 'job numbers in comments'],
               'files': inventory})
    print(f'Exported {len(logs)} numbered attempts, {len(checkpoints)} checkpoints, {len(inventory)} source-backed files.')


if __name__ == '__main__':
    main()
