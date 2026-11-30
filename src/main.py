import os

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["NUMEXPR_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"

import io
import sys
from contextlib import redirect_stdout, redirect_stderr
import re
import time
from pathlib import Path
import importlib
from model_builder_and_solver import Model_Builder
from pre_and_postprocessing import Pre_and_Postprocessor
from binary_row_repair import Binary_Row_Repairer
from result_analyzer import Result_Analyzer
from pyomo.environ import Var, SolverFactory
from pyomo.opt import TerminationCondition


# total time limit (seconds) of the Ipopt methods CR and CR+ (all calls of one run together, measured like the reported solving time:
# wall clock since start_time without the theta step); every Ipopt call gets the remaining budget as max_cpu_time.
# SCIP and SCIP-FF have their own limit of 3600 s (limits/time).
TOTAL_TIME_LIMIT = 3600
# if less than this (seconds) of the budget is left before an Ipopt call, the call is skipped (time limit)
MIN_REMAINING_TIME = 1

result_file = "RESULTS_SCIP_missing2"
# common result file of the new instance set: CR/CR+ with theta (ipopt_theta, ipopt_post_theta), SCIP (scip_*), SCIP-FF (scip_*_ff);
# it is written with the extended header (theta columns), see Result_Analyzer.EXTENDED_FORMAT_FILES
result_file_new_set = "RESULTS_new_instance_set"

'''
use_scip = True
use_warmstart = True
use_postprocessing = False
'''

instance_name = sys.argv[1]

if sys.argv[2] == "True":
    use_scip = True
    use_postprocessing = False
    # SCIP variant: fifth argument "True" = SCIP-FF (stop at the first feasible point), absent or anything else = plain SCIP
    use_scip_ff = len(sys.argv) > 5 and sys.argv[5] == "True"
    result_file = result_file_new_set
    if sys.argv[3] == "True":
        use_warmstart = True
        if sys.argv[4] == "True":
            warmstart_only_bin_vars = True
        else:
            warmstart_only_bin_vars = False
    else:   
        use_warmstart = False
        warmstart_only_bin_vars = False
else:   
    use_scip = False
    use_warmstart = False
    warmstart_only_bin_vars = False
    if sys.argv[5] == "True":
        use_postprocessing = True
    else:   
        use_postprocessing = False
    
    
# optional theta-relaxation of binary-only constraints (Remark 3.4), only for the Ipopt methods:
# sixth argument "True" switches it on, absent or anything else = off (old behaviour)
use_theta = False
if len(sys.argv) > 6 and sys.argv[6] == "True":
    if use_scip:
        print("The theta-relaxation is only available for the Ipopt methods; the flag is ignored for SCIP.")
    else:
        use_theta = True
        result_file = result_file_new_set

# optional repair of the rounded binary vector before the second solve of CR+ (method "C1A", ipopt_post_theta_repair,
# see binary_row_repair.py and 03-code/remarks/c1a_repair_method_2026_11_19.md): seventh argument "True" switches it on,
# absent or anything else = off (old behaviour); only together with postprocessing (CR+) and theta, not for SCIP
use_repair = False
if len(sys.argv) > 7 and sys.argv[7] == "True":
    if use_scip or not (use_postprocessing and use_theta):
        print("The repair of the rounded binary vector is only available for CR+ with theta (arguments 2 = False, 5 = True, 6 = True); the flag is ignored.")
    else:
        use_repair = True
    
use_preprocessing = False
use_C_Relaxation = True

method = "ipopt"
if use_scip:
    method = "scip_cold"
    if use_warmstart:
        method = "scip_warm"
        if warmstart_only_bin_vars:
            method = "scip_bins"
    if use_scip_ff:
        method += "_ff"
else:
    if use_preprocessing:
        method += "_pre"
        use_postprocessing = False
    if use_postprocessing:
        method += "_post"
    if use_theta:
        method += "_theta"
    if use_repair:
        method += "_repair"
    
    
obj_val = None
nr_nodes = None

solving_time = None
solving_time_C_ref = None
solving_time_C_rel = None
solving_time_C_ref_2 = None
solving_time_aux_MINLP = None
solving_time_scip_MINLP = None

nr_nonbinary_binaries = None
warmstart_was_possible = False
nr_aux_problems = 0

# theta step (not counted in the solving time): accumulated time and statistics
time_theta_prep = 0.0
theta_stats = None

# repair step (counted in the solving time): result columns, see Binary_Row_Repairer.repair
repair_info = None
if use_repair:
    repair_info = {"repair_used": False, "repair_reason": "first solve optimal, no C-relaxation", "repair_n_bo_rows": None,
                   "repair_n_bo_viol_before": None, "repair_n_bo_viol_after": None, "repair_flips": None,
                   "repair_restarts": None, "repair_n_changed": None, "time_repair": None}

def remaining_time_budget():
    # remaining part of TOTAL_TIME_LIMIT for the Ipopt methods (start_time and time_theta_prep are set below / in the main loop)
    return TOTAL_TIME_LIMIT - (time.time() - start_time - time_theta_prep)

data_directory = Path("../data").resolve()   # absolute path to the data folder
sys.path.insert(0, str(data_directory.parent))  # add parent folder to Python path

# instances are searched in data/; if there is none, in this order also in the subfolders
# data/contains_trivial_binary_vars/, data/few_degrees_of_freedom/, data/only_binary_vars/few_degrees_of_freedom/
# (the first folder that contains <instance_name>.py is used; an unknown name does nothing)
subfolders = ["contains_trivial_binary_vars", "few_degrees_of_freedom", "only_binary_vars/few_degrees_of_freedom"]
search_directories = []
for d in [data_directory] + [data_directory / s for s in subfolders]:
    if d.is_dir() and any(f.is_file() and f.suffix == ".py" and f.stem == instance_name for f in d.iterdir()):
        search_directories = [d]
        break

for file in [f for d in search_directories if d.is_dir() for f in d.iterdir()]:
    if file.is_file() and file.suffix == ".py" and file.stem == instance_name:
        module_name = ".".join([data_directory.name] + list(file.parent.relative_to(data_directory).parts) + [file.stem])
        mod = importlib.import_module(module_name)
        
        print(instance_name)
        start_time = time.time()
        
        if use_preprocessing:
            # solve relaxed model
            print("\n SOLVE C-RELAX. \n")
            pre_and_postprocessor = Pre_and_Postprocessor(mod, use_C_Relaxation, use_theta)
            init_values_C_rel, termination_condition_C_rel = pre_and_postprocessor.preprocessing()
        else: 
            init_values_C_rel = False
        
############################################################################################################################################      
        if use_scip:
            if use_warmstart:
                ### solve continuous ref
                init_values = False
                use_preprocessing = False
                print("\n SOLVE C-REFORMULATION FOR WARMSTART. \n")
                nr_aux_problems += 1
                start_time_C_ref = time.time()
                model_builder_C_ref = Model_Builder(mod, use_preprocessing, init_values_C_rel, instance_name)
                obj_val_C_ref, termination_condition_C_ref, nr_nonbinary_binaries_C_ref, sense_C_ref, init_values_C_ref = model_builder_C_ref.solve_continuous_reformulation()
                solving_time_C_ref = time.time() - start_time_C_ref
                
                if termination_condition_C_ref in ["optimal", "locallyOptimal"]:
                    print("We have a point for warmstart.")
                else:
                    # if continuous ref is infeasible, then solve continuous relax
                    # solve relaxed model
                    use_preprocessing = True
                    print("\n SOLVE C-RELAXATION FOR WARMSTART. \n")
                    nr_aux_problems += 1
                    start_time_C_rel = time.time()
                    pre_and_postprocessor = Pre_and_Postprocessor(mod, use_C_Relaxation)
                    init_values_C_rel, termination_condition_C_rel = pre_and_postprocessor.preprocessing()
                    solving_time_C_rel = time.time() - start_time_C_rel
                    
                    if termination_condition_C_rel in ["optimal", "locallyOptimal"]:
                        # re-optimize original model with new initial values (expensive because 3 clones of the model)
                        print("\n SOLVE C-REFORMULATION AGAIN FOR WARMSTART. \n")
                        nr_aux_problems += 1
                        start_time_C_ref_2 = time.time()
                        model_builder_C_ref = Model_Builder(mod, use_preprocessing, init_values_C_rel, instance_name)
                        obj_val_C_ref, termination_condition_C_ref, nr_nonbinary_binaries_C_ref, sense_C_ref, init_values_C_ref = model_builder_C_ref.solve_continuous_reformulation()
                        solving_time_C_ref_2 = time.time() - start_time_C_ref_2
                    else:
                        use_warmstart = False ### we dont have init_values in this case
                        
            ##### solve MINLP directly using SCIP    
            m = mod.model.clone()
            solver = SolverFactory('scip')
            solver.options['limits/time'] = 3600
            solver.options['nlp/solver'] = '"ipopt"'
            solver.options['nlpi/ipopt/linear_solver'] = '"ma86"'
            solver.options['src/lpi'] = '"grb"'
            #solver.options['nlpi/ipopt/print_level'] = 7
            if use_scip_ff:
                solver.options['limits/solutions'] = 1   # SCIP-FF: stop at the first feasible point
            
            
            ################### just for testing
            #for v in m.component_data_objects(Var, descend_into=True):
            #    if v.is_binary():
            #        v.value = 0.5
                    
                    
            
            #### change initial values when using warmstart
            if use_warmstart:
                if termination_condition_C_ref in ["optimal", "locallyOptimal"]:
                    warmstart_was_possible = True
                    if warmstart_only_bin_vars:
                        for v in m.component_data_objects(Var, descend_into=True):
                            if v.name in init_values_C_ref:
                                if v.is_binary():
                                    v.value = init_values_C_ref[v.name]
                    else:
                        start_time_aux_MINLP = time.time()
                        m_aux = mod.model.clone()
                        solver_m_aux = SolverFactory('scip')
                        solver_m_aux.options['limits/time'] = 3600
                        solver_m_aux.options['nlp/solver'] = '"ipopt"'
                        solver_m_aux.options['nlpi/ipopt/linear_solver'] = '"ma86"'
                        solver_m_aux.options['src/lpi'] = '"grb"'
                        
                        nr_continuous_vars = 0
                        for v in m_aux.component_data_objects(Var, descend_into=True):
                            if v.name in init_values_C_ref:
                                if v.is_binary():
                                    v.fix(init_values_C_ref[v.name])
                                else:
                                    nr_continuous_vars += 1
                        if nr_continuous_vars >= 1:            
                            ### solve model with all binaries fixed to get values for the continuous variables that do not violate scip tolerances
                            print("\n SOLVE AUXILIARY MINLP WITH FIXED BINARY VARIABLES FOR WARMSTART. \n")
                            nr_aux_problems += 1
                            results_m_aux = solver_m_aux.solve(m_aux, tee=True, load_solutions=False)
                            solving_time_aux_MINLP = time.time() - start_time_aux_MINLP
                            
                            if results_m_aux.solver.termination_condition in ["optimal", "locallyOptimal"]:
                                m_aux.solutions.load_from(results_m_aux)
                                init_values_m_aux = {v.name: (round(v.value) if v.is_binary() else v.value) for v in m_aux.component_data_objects(Var)}
                                for v in m.component_data_objects(Var, descend_into=True):
                                    if v.name in init_values_m_aux:
                                        v.value = init_values_m_aux[v.name]
                
                        del m_aux
                    
            #log_file_name = f"logfiles/{self.instance_name}_ipopt_out.txt"
            print("\n SOLVE THE ORIGINAL MINLP! \n")
            start_time_scip_MINLP = time.time()
            
            ######################################################################################
            '''
            buffer = io.StringIO()
            with redirect_stdout(buffer), redirect_stderr(buffer):
                results = solver.solve(m, tee=True, load_solutions=False)     # logfile=log_file_name
                
            output = buffer.getvalue()
            
            for line in output.splitlines():
                match = re.search(r"Solving Nodes\s*:\s*(\d+)", line)
                if match:
                    nr_nodes = int(match.group(1))
                    break
            
            print("Node count:", nr_nodes)
            '''
            results = solver.solve(m, tee=True, load_solutions=False) 
            ######################################################################################
            termination_condition = results.solver.termination_condition
            solving_time_scip_MINLP = time.time() - start_time_scip_MINLP
            
            print("Solver termination condition:", results.solver.termination_condition)
            if len(results.solution) > 0:
                m.solutions.load_from(results)
                obj_val = m.obj()
            else:
                obj_val = "unknown"
            
            '''
            if results.solver.termination_condition in ["optimal", "locallyOptimal", "infeasible"]:
                m.solutions.load_from(results)
                obj_val = m.obj()
            else:
                obj_val = "unknown"
                nr_nodes = "unknown"
            '''    
            nr_nonbinary_binaries = 0
            sense = None
            if m.obj.sense == 1:
                sense = "min"
            elif m.obj.sense == -1:
                sense = "max"
            else:
                sense = "???"
        else:
############################################################################################################################################
            ####### solve C-Reformulation using Ipopt
            print("\n SOLVE THE C-REFORMULATION. \n")
            model_builder = Model_Builder(mod, use_preprocessing, init_values_C_rel, instance_name, use_theta)
            obj_val, termination_condition, nr_nonbinary_binaries, sense, init_values_C_ref = model_builder.solve_continuous_reformulation(time_limit=remaining_time_budget())
            if use_theta:
                theta_stats = model_builder.theta_stats
                time_theta_prep += theta_stats["time_theta_prep"]
            
            # a call that stops at the time limit ends the run with the status maxTimeLimit (no further calls)
            if use_postprocessing and termination_condition not in ["optimal", "locallyOptimal", "maxTimeLimit"]:
                remaining_time = remaining_time_budget()
                if remaining_time < MIN_REMAINING_TIME:
                    print("Total time limit reached, the C-relaxation is skipped.")
                    obj_val, termination_condition = "unknown", TerminationCondition.maxTimeLimit
                else:
                    # solve relaxed model
                    use_preprocessing = True
                    print("\n SOLVE THE C-RELAXATION. \n")
                    pre_and_postprocessor = Pre_and_Postprocessor(mod, use_C_Relaxation, use_theta)
                    init_values_C_rel, termination_condition_C_rel = pre_and_postprocessor.preprocessing(time_limit=remaining_time)
                    if termination_condition_C_rel == "maxTimeLimit":
                        obj_val, termination_condition = "unknown", TerminationCondition.maxTimeLimit
                    elif termination_condition_C_rel in ["optimal", "locallyOptimal"]:
                        if use_repair:
                            # C1A: repair the rounded binary vector on the original binary-only rows (WalkSAT, binary_row_repair.py);
                            # the continuous values are carried over by Model_Builder as before
                            repairer = Binary_Row_Repairer(mod)
                            init_values_C_rel, repair_info = repairer.repair(init_values_C_rel)
                        remaining_time = remaining_time_budget()
                        if remaining_time < MIN_REMAINING_TIME:
                            print("Total time limit reached, the second solve is skipped.")
                            obj_val, termination_condition = "unknown", TerminationCondition.maxTimeLimit
                        else:
                            # re-optimize original model with new initial values (expensive because 3 clones of the model)
                            print("\n SOLVE THE C-REFORMULATION WITH NEW INITIAL VALUES. \n")
                            model_builder = Model_Builder(mod, use_preprocessing, init_values_C_rel, instance_name, use_theta)
                            obj_val, termination_condition, nr_nonbinary_binaries, sense, init_values_C_ref = model_builder.solve_continuous_reformulation(time_limit=remaining_time)
                            if use_theta:
                                time_theta_prep += model_builder.theta_stats["time_theta_prep"]
                    
        solving_time = time.time() - start_time
        
        theta_info = None
        if use_theta:
            # the theta step does not count towards the solving time
            solving_time -= time_theta_prep
            theta_info = {key: theta_stats[key] for key in ["n_relaxed_binary_only_constraints", "n_relaxed_fixed_binaries", "n_skipped_constraints", "min_theta_used"]}
            theta_info["time_theta_prep"] = time_theta_prep
            print("Time of the theta step (not included in the solving time): %.2f s" % time_theta_prep)
        
        result_analyzer = Result_Analyzer(method, result_file, instance_name, obj_val, solving_time, nr_nodes, solving_time_C_ref, solving_time_C_rel, solving_time_C_ref_2, solving_time_aux_MINLP, solving_time_scip_MINLP, termination_condition, nr_nonbinary_binaries, sense, warmstart_was_possible, nr_aux_problems, theta_info, repair_info)
        result_analyzer.save_results()
        
    
sys.path.pop(0)
    
    
    
    
