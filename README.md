# Continuous reformulations preserving constraint qualifications: code and instances

Code, instances, and results for the numerical study of the paper on continuous
reformulations of mixed-binary nonlinear problems (MBNLPs) that preserve constraint
qualifications. The methods `CR` and `CR+` solve the reformulation with Ipopt; they are
compared with `SCIP` and `SCIP-FF` (SCIP stopped at the first feasible point).

## Contents

- `src/` contains the code.
  - `main.py` solves one instance with one method; `model_builder_and_solver.py`,
    `pre_and_postprocessing.py`, `theta_relaxer.py`, `binary_row_repair.py`, and
    `result_analyzer.py` are its components.
  - `submit_new_set_jobs.sh`, `theta_jobscript.sh`, `submit_repair_jobs.sh`,
    `repair_jobscript.sh`, and `periodic_merge.sh` are the Slurm scripts used on the cluster;
    `merge_results.py` merges the per-job result files.
  - `names_new_instance_set_653.txt` lists the 653 instances of the study;
    `new_instance_set_info.csv` gives the instance data.
- `data/instances_653.zip` contains the 653 instances (MINLPLib, as Pyomo models).
- `results/RESULTS_new_instance_set_with_repair.csv` contains the results of the study.
- `lean/` contains the Lean 4 formalization of the mathematical results of the paper
  (Lean and mathlib v4.34.0). It is independent of the numerical code; build instructions and
  the map from the paper's results to the Lean declarations are in `lean/README.md`.

## Setup

```bash
conda env create -f src/pyomo_environment.yml
conda activate pyomo_env
```

The study used Python 3.11, Pyomo 6.10.0, Ipopt 3.14.19, and SCIP 10.0.2 with a time limit of
one hour per run. SCIP is not part of the environment file and has to be installed separately.

Unpack the instances into `data/`:

```bash
unzip data/instances_653.zip -d data
```

## Running

Run from `src/`. The arguments of `main.py` are
`<instance> <use_scip> <warmstart> <bin-only warmstart> <postprocessing or SCIP-FF> <theta> <repair>`,
see the comments at the top of `main.py` and the header of `submit_new_set_jobs.sh`. For
example, `python3 main.py alan False False False True True` runs CR+ with the theta relaxation on
the instance `alan`. Without `SUBMIT=1`, `submit_new_set_jobs.sh` only prints the Slurm commands:

```bash
bash submit_new_set_jobs.sh names_new_instance_set_653.txt
```

The Slurm scripts in `src/` contain the module names, library paths, and the working directory of the
cluster on which the study was run; adapt these to your own cluster before submitting jobs.
