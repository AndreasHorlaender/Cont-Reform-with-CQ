from pyomo.environ import Reals, Var, Constraint, SolverFactory
from pyomo.opt import TerminationCondition
import importlib

# Ipopt CPU time limit (seconds) of a call that gets no explicit time_limit (old behaviour)
DEFAULT_IPOPT_MAX_CPU_TIME = 1800

class Pre_and_Postprocessor:
    
    def __init__(self, mod, use_C_relaxation, use_theta=False):
        self.mod = mod
        self.m_approx = self.mod.model.clone()  
        self.epsilon = 1e-2
        self.use_C_relaxation = use_C_relaxation
        self.use_theta = use_theta

    def preprocessing(self, time_limit=None):
        # time_limit: Ipopt CPU time limit in seconds (remaining part of the total time budget of the method, see
        # TOTAL_TIME_LIMIT in main.py); None = DEFAULT_IPOPT_MAX_CPU_TIME as before
        bin_var_names = []
        if self.use_C_relaxation:
            for v in list(self.m_approx.component_data_objects(Var)):
                if v.is_binary():
                    bin_var_names.append(v.name)
                    # theta mode: keep tighter original bounds, so that fixed binaries stay fixed
                    lb_orig, ub_orig = v.lb, v.ub
                    # change binary to continuous and unbounded
                    v.domain = Reals
                    if self.use_theta:
                        lb_new = max(0, lb_orig) if lb_orig is not None else 0
                        ub_new = min(1, ub_orig) if ub_orig is not None else 1
                        v.setlb(lb_new)
                        v.setub(ub_new)
                        v.value = min(max(0.5, lb_new), ub_new)
                    else:
                        v.setlb(0)
                        v.setub(1)
                        v.value = 0.5
        else:
            for v in list(self.m_approx.component_data_objects(Var)):
                if v.is_binary():
                    bin_var_names.append(v.name)
                    # change binary to continuous and unbounded
                    v.domain = Reals
                    v.setlb(None)
                    v.setub(None)
                    v.value = 0.5
                    
                    # add an auxiliary variable
                    #aux_name = f"{v.name}_aux"
                    #self.m_approx.add_component(aux_name, Var(within=Reals, initialize=0.5))
                    #aux_var = getattr(self.m_approx, aux_name)
                    
                    # add constraints
                    self.m_approx.add_component(f"{v.name}_aux_con1", Constraint(expr = v * (1-v) <= self.epsilon))
                    self.m_approx.add_component(f"{v.name}_aux_con2", Constraint(expr = v * (1-v) >= -self.epsilon))
                    #self.m_approx.add_component(f"{v.name}_aux_con3", Constraint(expr = v + aux_var - 1 <= self.epsilon))
                    #self.m_approx.add_component(f"{v.name}_aux_con4", Constraint(expr = v + aux_var - 1 >= -self.epsilon))
              
        
        solver = SolverFactory('ipopt')
        solver.options['max_cpu_time'] = DEFAULT_IPOPT_MAX_CPU_TIME if time_limit is None else time_limit
        #solver.options['tol'] = 1e-5
        #solver.options['constr_viol_tol'] = 1e-5
        solver.options['linear_solver'] = 'ma86'
        #solver.options['print_level'] = 1
        
        #log_file_name = f"logfiles/nstance_presolve_out.txt"
        results = solver.solve(self.m_approx, tee=True, load_solutions=False)     # logfile=log_file_name
        
        self.init_values = False
        self.term_cond_relax = results.solver.termination_condition
        if results.solver.id == 401 or "Maximum CPU Time Exceeded" in str(results.solver.message):
            # Pyomo reports the Ipopt stop at max_cpu_time (solve result number 401) as maxIterations;
            # report it as a time limit, like the time limit of SCIP
            self.term_cond_relax = TerminationCondition.maxTimeLimit
        if self.term_cond_relax in ["optimal", "locallyOptimal", "infeasible"]:
            self.m_approx.solutions.load_from(results)
            self.init_values = {v.name: (round(v.value) if v.name in bin_var_names else v.value) for v in self.m_approx.component_data_objects(Var)}

        del self.m_approx
        return self.init_values, self.term_cond_relax
    
    
    
    
    
    def postprocessing(self):
        print("Rel Gap ausrechnen zur optimalen Lösung auf der Website (der Library)")
        print("TODO: round values for the binary variables in the postprocessing step!")
        print("")
        print("Write that we changed the initial values for all binary vars in each .py file to zero. This does not matter because we change it later anyway but if the initial value is fractional, we get an error while reading the file(s)")
        print("")
        print("If primal feasibility improves and dual infeasibility does not, than this is often when LICQ is nearly violated, i.e., the KKT system has no unique solution. Then apply the epsilon trick for those instances. They usually get the termination condition maxIterations.")
        print("")
        print("Andere NLP Solver benutzen, die es in Pyomo gibt.")
        
        
