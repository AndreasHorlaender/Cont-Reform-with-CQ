#!/bin/bash
#SBATCH -t 00-1:30:00                # time limit set to x minutes
#SBATCH -N 1 # = --nodes -> number of nodes used
#SBATCH -n 1   # = -- ntasks -> total number of cores used across all nodes
#SBATCH --mem=30GB           # xG of memory are reserved
#SBATCH --constraint=XEON_SP_6126 # run on same processor skylake only to compare runtimes
#SBATCH -J Jobname          # the job is named Jobname
#SBATCH --mail-type=NONE      # an email is send at the end of the job

# arguments: $1 instance name, $2 use_scip, $3 warmstart, $4 bin-only warmstart, $5 postprocessing (CR+), $6 theta ("True" = theta-relaxation of binary-only constraints), $7 repair ("True" = repair of the rounded binary vector before the second solve, method ipopt_post_theta_repair)

echo $1 $2 $3 $4 $5 $6 $7
module purge
module load miniforge3/latest
module load scip/10
unset PYTHONPATH
#module load gurobi/12.0
#module load ilog/22.1
#export PYTHONPATH=/software/ilog/22.1.1/cplex/python/3.10/x86-64_linux

export OMP_NUM_THREADS=1
export MKL_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1
export NUMEXPR_NUM_THREADS=1
export VECLIB_MAXIMUM_THREADS=1

. ~/anaconda3/etc/profile.d/conda.sh
conda activate pyomo_env

unset PYTHONPATH

export LD_LIBRARY_PATH=$HOME/hsl/lib64:$LD_LIBRARY_PATH
export LD_LIBRARY_PATH=/software/gurobi/12.0.0/linux64/lib:$LD_LIBRARY_PATH
export LD_LIBRARY_PATH=/software/scip/10.0.2/lib:$LD_LIBRARY_PATH
export GRB_LICENSE_FILE=/software/gurobi/gurobi.lic


cd ~/Desktop/MINLP_solver/src


start=$(date +%s%3N)

python3 main.py $1 $2 $3 $4 $5 $6 $7

end=$(date +%s%3N)

runtime_ms=$((end - start))

runtime_sec=$(awk "BEGIN {printf \"%.3f\", $runtime_ms/1000}")

echo "Runtime: $runtime_sec seconds"


conda deactivate
