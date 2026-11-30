#!/bin/bash
# Submit the theta runs (CR+ with theta-relaxation, method ipopt_post_theta) for a list of instance names.
#
# usage:  bash submit_theta_jobs.sh <names_file> [first_line] [last_line]
#   <names_file>  one instance name per line, e.g. names_theta_run.txt
#   first_line, last_line  optional range of lines of the file (default: whole file)
#
# Default is a dry run: the sbatch commands are only printed.
# They are submitted only if the environment variable SUBMIT=1 is set:
#   SUBMIT=1 bash submit_theta_jobs.sh names_theta_run.txt
#
# Optional: the environment variable MEM overrides the memory request of theta_jobscript.sh
# (the #SBATCH --mem=30GB line), e.g. for a first run with 8 GB:
#   MEM=8GB SUBMIT=1 bash submit_theta_jobs.sh names_theta_run.txt 1 3
#
# arguments of theta_jobscript.sh: <name> use_scip warmstart bin-only postprocessing theta

names_file=$1
first=${2:-1}
last=${3:-999999}

if [ -z "$names_file" ] || [ ! -f "$names_file" ]; then
    echo "usage: bash submit_theta_jobs.sh <names_file> [first_line] [last_line]"
    exit 1
fi

n=0
line_nr=0
while read -r name || [ -n "$name" ]; do
    line_nr=$((line_nr + 1))
    if [ "$line_nr" -lt "$first" ] || [ "$line_nr" -gt "$last" ]; then
        continue
    fi
    if [ -z "$name" ]; then
        continue
    fi
    mem_opt=""
    if [ -n "$MEM" ]; then
        mem_opt="--mem=$MEM"
    fi
    cmd="sbatch $mem_opt -J th_$name theta_jobscript.sh $name False False False True True"
    if [ "$SUBMIT" = "1" ]; then
        echo "submit: $cmd"
        $cmd
    else
        echo "dry run: $cmd"
    fi
    n=$((n + 1))
done < "$names_file"

if [ "$SUBMIT" = "1" ]; then
    echo "$n jobs submitted."
else
    echo "$n jobs (dry run, nothing submitted; use SUBMIT=1 to submit)."
fi
