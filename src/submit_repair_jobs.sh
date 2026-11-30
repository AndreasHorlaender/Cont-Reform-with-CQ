#!/bin/bash
# Submit the jobs of the repair variant C1A (method ipopt_post_theta_repair = CR+ with a WalkSAT repair of the rounded
# binary vector before the second solve, see binary_row_repair.py and remarks/c1a_repair_method_2026_11_19.md):
# one job per instance, plus periodic merge job(s). Same pattern as submit_new_set_jobs.sh (not edited).
#
# usage:  bash submit_repair_jobs.sh <names_file>
#   <names_file>  one instance name per line, e.g. names_new_instance_set_653.txt (the 653 instances of the theta study)
#
# Default is a dry run: the sbatch commands are only printed. They are submitted only if SUBMIT=1 is set:
#   SUBMIT=1 bash submit_repair_jobs.sh names_new_instance_set_653.txt
# Optional: MEM overrides the memory request of repair_jobscript.sh (#SBATCH --mem=30GB).
#
# Every job runs repair_jobscript.sh <name> False False False True True True (arguments of main.py: instance, use_scip,
# warmstart, bin-only warmstart, postprocessing, theta, repair) and writes its own part file
# ../results/csv/RESULTS_new_instance_set_parts/<name>__ipopt_post_theta_repair.csv (different file from the part of CR+,
# <name>__ipopt_post_theta.csv, so no row of the existing study is replaced); the merge job(s) (periodic_merge.sh) merge the
# parts incrementally into ../results/csv/RESULTS_new_instance_set.csv. The part has 9 extra columns (repair_*, time_repair)
# after the theta columns; merge_results.py pads the older rows with empty cells.
#
# The merge jobs get the ids in chunks of at most CHUNK ids (colon-separated list in WATCH_JOBIDS), as in submit_new_set_jobs.sh.

names_file=$1
CHUNK=${CHUNK:-5000}

if [ -z "$names_file" ] || [ ! -f "$names_file" ]; then
    echo "usage: bash submit_repair_jobs.sh <names_file>"
    exit 1
fi

mem_opt=""
if [ -n "$MEM" ]; then
    mem_opt="--mem=$MEM"
fi

prefix="threp"
args="False False False True True True"

jobids=()
n=0
while read -r name || [ -n "$name" ]; do
    if [ -z "$name" ]; then
        continue
    fi
    cmd="sbatch --parsable $mem_opt -J ${prefix}_$name repair_jobscript.sh $name $args"
    if [ "$SUBMIT" = "1" ]; then
        jid=$($cmd)
        echo "submitted $jid: $cmd"
        if [ -n "$jid" ]; then
            jobids+=("$jid")
        else
            echo "WARNING: sbatch returned no job id for: $cmd"
        fi
    else
        echo "dry run: $cmd"
    fi
    n=$((n + 1))
done < "$names_file"

if [ "$SUBMIT" = "1" ]; then
    total=${#jobids[@]}
    if [ "$total" -eq 0 ]; then
        echo "no jobs submitted, no merge job."
        exit 0
    fi
    start=0
    while [ "$start" -lt "$total" ]; do
        dep=$(IFS=:; echo "${jobids[*]:$start:$CHUNK}")
        sbatch --export=ALL,WATCH_JOBIDS="$dep" periodic_merge.sh
        start=$((start + CHUNK))
    done
    echo "$n jobs submitted, $(( (total + CHUNK - 1) / CHUNK )) merge job(s) submitted."
else
    echo "dry run: sbatch --export=ALL,WATCH_JOBIDS=<ids of the $n jobs above, in chunks of $CHUNK> periodic_merge.sh"
    echo "$n jobs (dry run, nothing submitted; use SUBMIT=1 to submit)."
fi
