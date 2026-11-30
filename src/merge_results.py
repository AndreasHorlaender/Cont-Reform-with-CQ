import argparse
import csv
import glob
import os
import socket
import sys
import time

'''
Merges the per-job result files written by Result_Analyzer.save_results()
(one file per instance x method, ../results/csv/<result_file>_parts/<instance>__<method>.csv)
into one CSV, ../results/csv/<result_file>.csv (default result_file: RESULTS_new_instance_set).
Pattern as in the MIQP-QP project, adapted; standard library only (the cluster environment has no pandas).

Safe to run repeatedly and safe to have two invocations overlap in time (e.g. the merge jobs of two
submission stages):

- A lock file ../results/csv/<result_file>_parts.lock (created via O_CREAT|O_EXCL, atomic also on network
  file systems) lets only one merge run at a time; a second invocation waits. A stale lock (crashed job) is
  not removed automatically: after LOCK_TIMEOUT_SECONDS the error message names the file to remove by hand.
- The merge is INCREMENTAL: it starts from the rows already in ../results/csv/<result_file>.csv and
  updates / adds the rows of the current part files, keyed by (name, method). Rows of earlier stages are
  never lost, also if their part files were removed meanwhile; a part for an existing key replaces that row
  (a re-run of the same instance and method wins).
- A wider header is accepted if the narrower one is a prefix of it (rows are padded with empty fields);
  other headers are skipped with a warning. The column order of the output is that of the part files.
- The output is written to a temp file in the same folder, flushed, and moved into place with os.replace.
  Rows keep their order (existing rows first, new rows appended in file name order), so a second run
  without new parts leaves the file byte-identical.
- --clean deletes the part files that were merged (only after the output is safely written). OFF by default;
  periodic_merge.sh does not use it. Never delete files without the user's permission.

Usage (from src/):
    python3 merge_results.py [result_file] [--clean]
'''

DEFAULT_RESULT_FILE = "RESULTS_new_instance_set"
LOCK_RETRY_SECONDS = 5
LOCK_TIMEOUT_SECONDS = 600


def acquire_lock(lock_path):
    start = time.time()
    waited_message_shown = False
    while True:
        try:
            fd = os.open(lock_path, os.O_CREAT | os.O_EXCL | os.O_WRONLY)
            with os.fdopen(fd, 'w') as f:
                f.write(f'{socket.gethostname()} pid={os.getpid()} at {time.ctime()}\n')
            return
        except FileExistsError:
            if time.time() - start > LOCK_TIMEOUT_SECONDS:
                raise TimeoutError(
                    f'Could not acquire lock {lock_path} after {LOCK_TIMEOUT_SECONDS}s -- '
                    'another merge_results.py run may still be going, or its lock is '
                    'stale (e.g. from a crashed job). If you are sure no other merge '
                    f'is running, delete {lock_path} and retry.')
            if not waited_message_shown:
                print(f'Another merge appears to be running (lock: {lock_path}); waiting...')
                waited_message_shown = True
            time.sleep(LOCK_RETRY_SECONDS)


def release_lock(lock_path):
    try:
        os.remove(lock_path)
    except FileNotFoundError:
        pass


def key_of(row, key_idx):
    return tuple(row[i] if i < len(row) else '' for i in key_idx)


def run(result_file, clean):
    part_dir = f'../results/csv/{result_file}_parts'
    out_path = f'../results/csv/{result_file}.csv'
    lock_path = f'../results/csv/{result_file}_parts.lock'

    os.makedirs('../results/csv', exist_ok=True)
    acquire_lock(lock_path)
    try:
        header = None
        rows_by_key = {}  # (name, method) -> row
        key_idx = (0, 1)  # columns 'name' and 'method'; set from the header below

        if os.path.exists(out_path):
            with open(out_path, newline='') as f:
                reader = csv.reader(f, delimiter=';')
                try:
                    header = next(reader)
                except StopIteration:
                    header = None
                if header is not None:
                    key_idx = (header.index('name'), header.index('method'))
                    for row in reader:
                        if row:
                            rows_by_key[key_of(row, key_idx)] = row

        part_paths = sorted(glob.glob(os.path.join(part_dir, '*.csv')))
        if not part_paths and header is None:
            print(f'No part files found in {part_dir} and no existing {out_path} -- nothing to merge.')
            return

        merged_paths = []
        for p in part_paths:
            with open(p, newline='') as f:
                reader = csv.reader(f, delimiter=';')
                try:
                    this_header = next(reader)
                except StopIteration:
                    print(f'Skipping empty part file (not deleted): {p}')
                    continue
                if header is None:
                    header = this_header
                    key_idx = (header.index('name'), header.index('method'))
                elif this_header != header:
                    if this_header[:len(header)] == header:      # part is wider: extend the header, pad the merged rows
                        header = this_header
                        for key, old_row in rows_by_key.items():
                            rows_by_key[key] = old_row + [''] * (len(header) - len(old_row))
                    elif header[:len(this_header)] == this_header:   # part is narrower: padded below
                        pass
                    else:
                        print(f'WARNING: header mismatch in {p}, skipping (not deleted).')
                        continue
                part_rows = [r for r in reader if r]
            if len(part_rows) != 1:
                print(f'WARNING: expected exactly 1 data row in {p}, found {len(part_rows)}; skipping (not deleted).')
                continue
            row = part_rows[0] + [''] * (len(header) - len(part_rows[0]))
            rows_by_key[key_of(row, key_idx)] = row
            merged_paths.append(p)

        tmp_out_path = f'{out_path}.tmp{os.getpid()}'
        with open(tmp_out_path, 'w', newline='') as f:
            writer = csv.writer(f, delimiter=';')
            writer.writerow(header)
            writer.writerows(rows_by_key.values())
            f.flush()
            os.fsync(f.fileno())
        os.replace(tmp_out_path, out_path)

        print(f'{out_path} now has {len(rows_by_key)} rows '
              f'({len(merged_paths)} part files merged this run).')

        if clean:
            deleted, missing = 0, 0
            for p in merged_paths:
                try:
                    os.remove(p)
                    deleted += 1
                except FileNotFoundError:
                    missing += 1  # already removed by a concurrent run -- fine
            msg = f'Deleted {deleted} merged part files from {part_dir}'
            if missing:
                msg += f' ({missing} were already gone)'
            print(msg)
    finally:
        release_lock(lock_path)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('result_file', nargs='?', default=DEFAULT_RESULT_FILE)
    parser.add_argument('--clean', action='store_true',
                        help='delete part files after they have been merged (off by default)')
    args = parser.parse_args()
    run(args.result_file, args.clean)
