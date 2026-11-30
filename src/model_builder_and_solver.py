from pyomo.environ import Reals, Var, Constraint, SolverFactory
from pyomo.opt import TerminationCondition
from theta_relaxer import Theta_Relaxer

# Ipopt CPU time limit (seconds) of a call that gets no explicit time_limit (SCIP warm-start path, old behaviour)
DEFAULT_IPOPT_MAX_CPU_TIME = 1800


class Model_Builder:
    
    def __init__(self, mod, use_preprocessing, init_values, instance_name, use_theta=False):
        self.mod = mod
        self.use_preprocessing = use_preprocessing
        self.init_values = init_values
        self.instance_name = instance_name
        self.use_theta = use_theta
        self.theta_stats = None
        
        self.m = self.mod.model.clone()

    def solve_continuous_reformulation(self, time_limit=None):
        # time_limit: Ipopt CPU time limit in seconds (remaining part of the total time budget of the method, see
        # TOTAL_TIME_LIMIT in main.py); None = DEFAULT_IPOPT_MAX_CPU_TIME as before
        sense = None
        if self.m.obj.sense == 1:
            sense = "min"
        elif self.m.obj.sense == -1:
            sense = "max"
        else:
            sense = "???"
            
        # optional theta-relaxation of binary-only constraints and of fixed binaries (Remark 3.4);
        # must happen before the binaries are made continuous
        theta_fixed_bounds = {}
        if self.use_theta:
            theta_relaxer = Theta_Relaxer(self.m)
            self.theta_stats = theta_relaxer.relax()
            theta_fixed_bounds = theta_relaxer.fixed_binary_bounds
            
        bin_var_names = []
        for v in list(self.m.component_data_objects(Var)):
            if v.is_binary():
                bin_var_names.append(v.name)
                # change binary to continuous and unbounded
                v.domain = Reals
                if v.name in theta_fixed_bounds:
                    # theta mode: binary fixed by its bounds keeps the fixing in relaxed form f-1/2 <= x <= f+1/2
                    v.setlb(theta_fixed_bounds[v.name][0])
                    v.setub(theta_fixed_bounds[v.name][1])
                else:
                    v.setlb(None)
                    v.setub(None)
                v.value = 0.5
                
                # add an auxiliary variable
                #aux_name = f"{v.name}_aux"
                #bin_var_names.append(aux_name)       ########### if one binary conditions is violated, this should affect both vars
                #self.m.add_component(aux_name, Var(within=Reals, initialize=0.5))
                #aux_var = getattr(self.m, aux_name)
                
                # add constraints
                self.m.add_component(f"{v.name}_aux_con1", Constraint(expr = v * (1-v) == 0))
                #self.m.add_component(f"{v.name}_aux_con2", Constraint(expr = v + aux_var - 1 == 0))
            if self.use_preprocessing:
                if v.name in self.init_values:
                    if v.name in bin_var_names:
                        v.value = self.init_values[v.name]
                        #aux_var.value = 1 - self.init_values[v.name]
                    else:
                        if v.ub and v.lb and self.init_values[v.name] <= v.ub and self.init_values[v.name] >= v.lb:
                            v.value = self.init_values[v.name]
                    
        
        
        solver = SolverFactory('ipopt')
        solver.options['max_cpu_time'] = DEFAULT_IPOPT_MAX_CPU_TIME if time_limit is None else time_limit
        #solver.options['tol'] = 1e-5
        #solver.options['constr_viol_tol'] = 1e-5
        solver.options['linear_solver'] = 'ma86'
        #solver.options['print_level'] = 1
        
        
        #log_file_name = "ipopt_log"
        results = solver.solve(self.m, tee=True, load_solutions=False)     # logfile=log_file_name
        term_cond = results.solver.termination_condition
        if results.solver.id == 401 or "Maximum CPU Time Exceeded" in str(results.solver.message):
            # Pyomo reports the Ipopt stop at max_cpu_time (solve result number 401) as maxIterations;
            # report it as a time limit, like the time limit of SCIP
            term_cond = TerminationCondition.maxTimeLimit
        
        print("Solver termination condition:", term_cond)
        print("Solver status:", results.solver.status)
        
        if term_cond in ["optimal", "locallyOptimal", "infeasible"]:
            self.m.solutions.load_from(results)
            obj_val = self.m.obj()
            print("\nobjective value:", obj_val)
            
            number_of_nonbinary_binaries = 0
            for v in self.m.component_data_objects(Var):
                if v.name in bin_var_names:
                    if v.value <= 0.99 and v.value >= 0.01:
                        number_of_nonbinary_binaries += 1
                        
            if term_cond in ["optimal", "locallyOptimal"]:
                self.init_values = {v.name: (round(v.value) if v.name in bin_var_names else v.value) for v in self.m.component_data_objects(Var)}
        
        else:
            obj_val = "unknown"
            number_of_nonbinary_binaries = "unknown"
            
        del self.m
        
        return obj_val, term_cond, number_of_nonbinary_binaries, sense, self.init_values
