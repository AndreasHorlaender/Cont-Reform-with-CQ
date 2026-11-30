#!/bin/bash
# Submit the jobs of the new instance set: one job per instance x method, plus periodic merge job(s).
#
# usage:  bash submit_new_set_jobs.sh <names_file> [methods]
#   <names_file>  one instance name per line, e.g. names_new_instance_set.txt
#   methods       optional, comma-separated subset of: cr, crplus, scip, scipff (default: all four)
#                 cr      CR  (Ipopt, theta)    method ipopt_theta       job name crth_<name>
#                 crplus  CR+ (Ipopt, theta)    method ipopt_post_theta  job name th_<name>
#                 scip    SCIP                  method scip_cold         job name scip_<name>
#                 scipff  SCIP-FF               method scip_cold_ff      job name scipff_<name>
#
# Default is a dry run: the sbatch commands are only printed. They are submitted only if SUBMIT=1 is set:
#   SUBMIT=1 bash submit_new_set_jobs.sh names_new_instance_set.txt
# Optional: MEM overrides the memory request of theta_jobscript.sh (#SBATCH --mem=30GB), e.g. MEM=8GB.
# Second stage (reruns of instances that ran out of memory, with more memory and perhaps only some methods):
#   MEM=30GB SUBMIT=1 bash submit_new_set_jobs.sh names_rerun.txt cr,crplus
#
# Every job writes its own part file into ../results/csv/RESULTS_new_instance_set_parts/; the merge job(s)
# (periodic_merge.sh, submitted with the ids of the compute jobs) merge them incrementally into
# ../results/csv/RESULTS_new_instance_set.csv, so rows of earlier stages are kept.
# Arguments of theta_jobscript.sh: <name> use_scip warmstart bin-only postprocessing theta
#
# The merge jobs get the ids in chunks of at most CHUNK ids (colon-separated list in the environment variable
# WATCH_JOBIDS; a single environment string / argument may be at most 128 kB, about 14000 ids). One merge job per chunk;
# several merge jobs are safe because merge_results.py is lock-protected.

names_file=$1
methods=${2:-cr,crplus,scip,scipff}
CHUNK=${CHUNK:-5000}

if [ -z "$names_file" ] || [ ! -f "$names_file" ]; then
    echo "usage: bash submit_new_set_jobs.sh <names_file> [cr,crplus,scip,scipff]"
    exit 1
fi

mem_opt=""
if [ -n "$MEM" ]; then
    mem_opt="--mem=$MEM"
fi

jobids=()
n=0
for method in ${methods//,/ }; do
    case $method in
        cr)     prefix="crth";   args="False False False False True" ;;
        crplus) prefix="th";     args="False False False True True" ;;
        scip)   prefix="scip";   args="True False False False" ;;
        scipff) prefix="scipff"; args="True False False True" ;;
        *) echo "unknown method '$method' (use cr, crplus, scip, scipff)"; exit 1 ;;
    esac
    while read -r name || [ -n "$name" ]; do
        if [ -z "$name" ]; then
            continue
        fi
        cmd="sbatch --parsable $mem_opt -J ${prefix}_$name theta_jobscript.sh $name $args"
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
done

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
