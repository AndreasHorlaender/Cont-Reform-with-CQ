import csv 
import os

class Result_Analyzer():
    
    # result files that are written with the theta columns for every row (empty cells if there is no theta step),
    # so that rows of different methods (ipopt_theta, ipopt_post_theta, scip_*, scip_*_ff) stay column-aligned in one file
    EXTENDED_FORMAT_FILES = ["RESULTS_new_instance_set"]
    
    # result files for which every job (one instance x one method) writes its own part file
    # ../results/csv/<result_file>_parts/<instance>__<method>.csv; merge them with merge_results.py
    PART_FILES = ["RESULTS_new_instance_set"]
    
    def __init__(self, method, result_file, instance_name, obj_val, solving_time, nr_nodes, solving_time_C_ref, solving_time_C_rel, solving_time_C_ref_2, solving_time_aux_MINLP, solving_time_scip_MINLP, termination_condition, nr_nonbinary_binaries, sense, warmstart_was_possible, nr_aux_problems, theta_info=None, repair_info=None):
        self.method = method
        self.result_file = result_file
        self.instance_name = instance_name
        self.obj_val = obj_val
        self.solving_time = solving_time
        self.nr_nodes = nr_nodes
        self.termination_condition = termination_condition
        self.nr_nonbinary_binaries = nr_nonbinary_binaries
        self.sense = sense
        self.warmstart_was_possible = warmstart_was_possible
        self.nr_aux_problems = nr_aux_problems
        self.solving_time_C_ref = solving_time_C_ref
        self.solving_time_C_rel = solving_time_C_rel
        self.solving_time_C_ref_2 = solving_time_C_ref_2
        self.solving_time_aux_MINLP = solving_time_aux_MINLP
        self.solving_time_scip_MINLP = solving_time_scip_MINLP
        self.theta_info = theta_info   # None (old file format) or dict with the theta columns
        self.repair_info = repair_info # None (all methods but ipopt_post_theta_repair) or dict with the repair columns
        
    def save_results(self):
        header = ['name', 'method', 'objective value', 'sense', 'time', 'nodes', 'termination_condition', 'warmstart_was_possbile', 'nr_aux_problems', 'time_C_ref', 'time_C_rel', 'time_C_ref_2', 'time_aux_MINLP', 'time_scip_MINLP']
        
        data = [self.instance_name, self.method, self.obj_val, self.sense, self.solving_time, self.nr_nodes, self.termination_condition, self.warmstart_was_possible, self.nr_aux_problems, self.solving_time_C_ref, self.solving_time_C_rel, self.solving_time_C_ref_2, self.solving_time_aux_MINLP, self.solving_time_scip_MINLP]
            
        theta_keys = ['time_theta_prep', 'n_relaxed_binary_only_constraints', 'n_relaxed_fixed_binaries', 'n_skipped_constraints', 'min_theta_used']
        if self.theta_info is not None:
            # theta mode: extra columns at the end
            header = header + theta_keys
            data = data + [self.theta_info[key] for key in theta_keys]
        elif self.result_file in self.EXTENDED_FORMAT_FILES:
            # no theta step (SCIP, SCIP-FF): same header, empty cells
            header = header + theta_keys
            data = data + [None] * len(theta_keys)
            
        repair_keys = ['repair_used', 'repair_reason', 'repair_n_bo_rows', 'repair_n_bo_viol_before', 'repair_n_bo_viol_after', 'repair_flips', 'repair_restarts', 'repair_n_changed', 'time_repair']
        if self.repair_info is not None:
            # repair mode (ipopt_post_theta_repair): extra columns after the theta columns; the rows of the other methods are
            # narrower and are padded by merge_results.py
            header = header + repair_keys
            data = data + [self.repair_info[key] for key in repair_keys]
            
        if self.result_file in self.PART_FILES:
            # Own file per job instead of appending to a shared file (many parallel jobs, network file system: header
            # duplicates / interleaved rows possible). 'w' via a temp file in the same folder + os.replace, so that a
            # concurrent merge_results.py sees either no file or the complete file; a re-run of the same instance and
            # method replaces its own part.
            part_dir = '../results/csv/' + self.result_file + '_parts'
            os.makedirs(part_dir, exist_ok=True)
            safe_method = self.method.replace('/', '-')
            part_path = part_dir + '/' + self.instance_name + '__' + safe_method + '.csv'
            tmp_path = part_path + '.tmp' + str(os.getpid())
            with open(tmp_path, 'w', newline='') as csvfile:
                writer = csv.writer(csvfile, delimiter=';')
                writer.writerow(header)
                writer.writerow(data)
                csvfile.flush()
                os.fsync(csvfile.fileno())
            os.replace(tmp_path, part_path)
            return
            
        with open('../results/csv/' + self.result_file + '.csv','a', newline='') as csvfile:
            writer = csv.writer(csvfile, delimiter=';')
            
            if os.stat('../results/csv/' + self.result_file + '.csv').st_size == 0: #wenn die Datei leer ist
                writer.writerow(header)
            writer.writerow(data)
            
            