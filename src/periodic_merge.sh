#!/bin/bash
#SBATCH -t 1-00:00:00                # 24h: has to cover however long the whole batch needs to drain through the queue
#SBATCH -N 1
#SBATCH -n 1
#SBATCH --mem=1GB
#SBATCH -J merge_results
#SBATCH --mail-type=NONE
#SBATCH --output=merge_results_%j.log   # %j = SLURM id of this job; check the file if the merge does not work as expected

# Merges results/csv/RESULTS_new_instance_set_parts/ into results/csv/RESULTS_new_instance_set.csv every 10 minutes
# as long as any compute job in $WATCH_JOBIDS (colon-separated SLURM job ids, passed with
# --export=ALL,WATCH_JOBIDS=... at submission) is still queued or running, then does one last merge and stops.
# The merge is incremental and lock-protected (merge_results.py), so merge jobs of several submission stages may overlap.
# No --clean: part files are never deleted (the user cleans up later). Standard-library Python only; called by full path,
# because the plain python3 after "conda activate" was a different Python on the compute nodes.

PY="$HOME/anaconda3/envs/pyomo_env/bin/python3"

cd ~/Desktop/MINLP_solver/src

if [ -z "$WATCH_JOBIDS" ]; then
    echo "WATCH_JOBIDS is empty -- submit this with --export=ALL,WATCH_JOBIDS=\"\$dep\"" >&2
    exit 1
fi

while squeue --noheader --jobs="$WATCH_JOBIDS" 2>/dev/null | grep -q .; do
    "$PY" merge_results.py
    sleep 600
done

"$PY" merge_results.py
