import argparse
import csv
import glob
import os
import sys
import tempfile

'''
Adds a failure row (own part file) for every (instance, method) pair of the new instance set that has no row yet,
so that the analysis sees these runs as unsolved instead of as missing. Only the Python standard library is used
(plus result_analyzer.py of this folder).

Grid: the instances of the names file x the four methods of the study
    ipopt_theta (CR), ipopt_post_theta (CR+), scip_cold (SCIP), scip_cold_ff (SCIP-FF).
A pair counts as present if it has a row in ../results/csv/RESULTS_new_instance_set.csv OR a part file
../results/csv/RESULTS_new_instance_set_parts/<instance>__<method>.csv (parts that are not merged yet count).

Status (column termination_condition): 'out_of_memory' for the pairs listed with --oom name:method (jobs that ran
out of memory), 'error' for every other missing pair (crash of the solver or of Ipopt). All other cells are empty:
objective value, sense, time, nodes, warmstart_was_possbile, nr_aux_problems, time_*, and the theta columns. The
analysis reads an empty objective cell as an unsolved run (.claude/scripts/ecdf_tikz.py: empty objective = error).

The part files are written with Result_Analyzer.save_results() (same 19-column header, same temp file + os.replace
as the real jobs), so merge_results.py merges them like job output. An existing part file is never overwritten
(skipped with a warning). This script does not merge and does not delete anything.

Safeguards (abort with an error message, nothing is written):
- a duplicate name in the names file, an unknown method or an instance outside the names file in --oom;
- an --oom pair that already has a row (it is not missing);
- the header of the merged csv differs from the header Result_Analyzer writes;
- more than MAX_MISSING_FRACTION of the instances is missing for some method (wrong csv, jobs not finished?);
- rows (merged csv or part files) with a method of the study for an instance that is not in the names file are
  only reported (e.g. the two excluded instances), they do not abort.
The counts of existing and missing pairs per method are always printed; compare them with your expectation.

Usage (from src/, like merge_results.py; dry run by default):
    python3 add_failure_rows.py --names names_new_instance_set_653.txt [--oom name:method ...] [--write]
'''

RESULT_FILE = "RESULTS_new_instance_set"
METHODS = ["ipopt_theta", "ipopt_post_theta", "scip_cold", "scip_cold_ff"]
METHOD_LABELS = {"ipopt_theta": "CR", "ipopt_post_theta": "CR+", "scip_cold": "SCIP", "scip_cold_ff": "SCIP-FF"}
STATUS_ERROR = "error"
STATUS_OOM = "out_of_memory"
MAX_MISSING_FRACTION = 0.05   # more missing pairs than this share of the instances for one method: abort


def read_names(path):
    with open(path) as f:
        names = [line.strip() for line in f if line.strip()]
    duplicates = sorted({n for n in names if names.count(n) > 1})
    if duplicates:
        sys.exit(f'ERROR: duplicate names in {path}: {duplicates}')
    return names


def pair_to_part_path(part_dir, name, method):
    # same file name as Result_Analyzer.save_results()
    return part_dir + '/' + name + '__' + method.replace('/', '-') + '.csv'


def read_merged_pairs(out_path):
    '''(header or None, set of (name, method)) of the merged csv.'''
    pairs = set()
    if not os.path.exists(out_path):
        return None, pairs
    with open(out_path, newline='') as f:
        reader = csv.reader(f, delimiter=';')
        try:
            header = next(reader)
        except StopIteration:
            return None, pairs
        if 'name' not in header or 'method' not in header:
            sys.exit(f'ERROR: {out_path} has no columns name/method; header: {header}')
        i, j = header.index('name'), header.index('method')
        for row in reader:
            if row:
                pairs.add((row[i] if i < len(row) else '', row[j] if j < len(row) else ''))
    return header, pairs


def read_part_pairs(part_dir):
    '''set of (name, method) taken from the file names <instance>__<method>.csv of the parts folder
    (a stray .tmp<pid> file of a running job does not match *.csv and is ignored).'''
    pairs = set()
    for p in glob.glob(os.path.join(part_dir, '*.csv')):
        base = os.path.basename(p)[:-len('.csv')]
        if '__' in base:
            name, method = base.rsplit('__', 1)
            pairs.add((name, method))
    return pairs


def make_analyzer(name, method, status):
    from result_analyzer import Result_Analyzer
    # arguments: method, result_file, instance_name, obj_val, solving_time, nr_nodes, solving_time_C_ref,
    # solving_time_C_rel, solving_time_C_ref_2, solving_time_aux_MINLP, solving_time_scip_MINLP,
    # termination_condition, nr_nonbinary_binaries, sense, warmstart_was_possible, nr_aux_problems, theta_info
    # None is written as an empty cell; theta_info=None + extended format file -> empty theta cells
    return Result_Analyzer(method, RESULT_FILE, name, None, None, None, None, None, None, None, None,
                           status, None, None, None, None, None)


def expected_header():
    '''Header that Result_Analyzer.save_results() writes for this result file, obtained by one dummy save in a
    temporary folder structure (cwd = <tmp>/src, so that ../results/... is inside the temporary folder).'''
    old_cwd = os.getcwd()
    with tempfile.TemporaryDirectory() as tmp:
        os.makedirs(tmp + '/src')
        os.chdir(tmp + '/src')
        try:
            make_analyzer('dummy', METHODS[0], STATUS_ERROR).save_results()
            with open(f'../results/csv/{RESULT_FILE}_parts/dummy__{METHODS[0]}.csv', newline='') as f:
                header = next(csv.reader(f, delimiter=';'))
        finally:
            os.chdir(old_cwd)
    return header


def main():
    parser = argparse.ArgumentParser(description='Adds failure rows (part files) for the missing (instance, method) pairs.')
    parser.add_argument('--names', required=True, help='names file, one instance per line')
    parser.add_argument('--oom', nargs='*', default=[], metavar='NAME:METHOD',
                        help=f'pairs that ran out of memory (status {STATUS_OOM}); methods: {", ".join(METHODS)}')
    parser.add_argument('--write', action='store_true', help='write the part files (default: dry run)')
    parser.add_argument('--max-missing-fraction', type=float, default=MAX_MISSING_FRACTION,
                        help='abort if a method misses more than this share of the instances '
                             f'(default {MAX_MISSING_FRACTION})')
    args = parser.parse_args()

    part_dir = f'../results/csv/{RESULT_FILE}_parts'
    out_path = f'../results/csv/{RESULT_FILE}.csv'
    names = read_names(args.names)
    name_set = set(names)

    oom = set()
    for item in args.oom:
        if ':' not in item:
            sys.exit(f'ERROR: --oom expects NAME:METHOD, got {item!r}')
        name, method = item.rsplit(':', 1)
        if method not in METHODS:
            sys.exit(f'ERROR: --oom {item!r}: unknown method {method!r} (use {", ".join(METHODS)})')
        if name not in name_set:
            sys.exit(f'ERROR: --oom {item!r}: instance {name!r} is not in {args.names}')
        oom.add((name, method))

    merged_header, merged_pairs = read_merged_pairs(out_path)
    part_pairs = read_part_pairs(part_dir)
    existing = merged_pairs | part_pairs
    print(f'merged csv {out_path}: {len(merged_pairs)} rows' + ('' if merged_header else ' (file not found or empty)'))
    print(f'parts folder {part_dir}: {len(part_pairs)} part files, {len(part_pairs - merged_pairs)} not merged yet')

    header_expected = expected_header()
    if merged_header is not None and merged_header != header_expected:
        sys.exit(f'ERROR: header of {out_path} differs from the part file header of Result_Analyzer:\n'
                 f'  csv:      {merged_header}\n  expected: {header_expected}')

    # pairs of the study outside the grid (reported only)
    outside = sorted(p for p in existing if p[1] in METHODS and p[0] not in name_set)
    if outside:
        print(f'NOTE {len(outside)} existing pairs of the study methods have an instance that is not in {args.names} '
              f'(ignored): {sorted({n for n, _ in outside})[:10]}{" ..." if len(outside) > 10 else ""}')

    missing = {m: [n for n in names if (n, m) not in existing] for m in METHODS}
    present = {m: len(names) - len(missing[m]) for m in METHODS}

    problems = []
    for item in sorted(oom - {(n, m) for m in METHODS for n in missing[m]}):
        problems.append(f'--oom pair {item[0]}:{item[1]} already has a row (it is not missing)')
    for m in METHODS:
        if len(missing[m]) > args.max_missing_fraction * len(names):
            problems.append(f'{METHOD_LABELS[m]} ({m}): {len(missing[m])} of {len(names)} instances missing, more than '
                            f'{args.max_missing_fraction:.0%} (wrong csv, or jobs not finished?)')

    print(f'\ngrid: {len(names)} instances x {len(METHODS)} methods = {len(names) * len(METHODS)} pairs')
    total_missing = 0
    for m in METHODS:
        print(f'\n{METHOD_LABELS[m]} ({m}): {present[m]} rows present, {len(missing[m])} missing')
        for n in missing[m]:
            print(f'    {n}: {STATUS_OOM if (n, m) in oom else STATUS_ERROR}')
        total_missing += len(missing[m])
    print(f'\nmissing pairs in total: {total_missing} (' + ', '.join(f'{METHOD_LABELS[m]} {len(missing[m])}'
                                                                   for m in METHODS) + f'), of them {len(oom)} '
          f'with status {STATUS_OOM}, {total_missing - len(oom)} with status {STATUS_ERROR}')
    print(f'rows after merging the new parts: {len(existing - set(outside)) + total_missing} '
          f'(+ {len(outside)} rows outside the grid, if they are in the merged csv)')

    if problems:
        sys.exit('\nERROR, nothing written:\n  ' + '\n  '.join(problems))

    if not args.write:
        print('\ndry run, nothing written (use --write)')
        return

    os.makedirs(part_dir, exist_ok=True)
    written, skipped = 0, 0
    for m in METHODS:
        for n in missing[m]:
            part_path = pair_to_part_path(part_dir, n, m)
            if os.path.exists(part_path):
                print(f'WARNING: part file exists, skipped (not overwritten): {part_path}')
                skipped += 1
                continue
            make_analyzer(n, m, STATUS_OOM if (n, m) in oom else STATUS_ERROR).save_results()
            written += 1
    print(f'\nwrote {written} part files into {part_dir}, skipped {skipped}. Merge with merge_results.py (not done here).')


if __name__ == '__main__':
    main()
