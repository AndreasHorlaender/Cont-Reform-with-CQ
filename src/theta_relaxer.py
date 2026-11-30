import time
import numpy as np
from pyomo.environ import Constraint, Var, value
from pyomo.core.expr.visitor import identify_variables
from pyomo.repn import generate_standard_repn

# Theta-relaxation of constraints that only depend on binary variables
# (Remark 3.4 of the paper). Optional step for the Ipopt methods, switched on
# by the command-line flag in main.py. Not used by any other method.
#
# For a constraint c(x_B) with lower bound l and upper bound u that only
# depends on binary variables, theta > 0 is chosen smaller than the violation
# of EVERY binary vector that violates the constraint, and the constraint is
# replaced by  l - theta <= c(x_B) <= u + theta  (missing bounds stay missing).
# A binary variable fixed by its bounds to f in {0,1} gets the bounds
# f - 1/2 <= x <= f + 1/2 in the reformulation (together with x(1-x)=0 this
# forces x = f, and the bounds are inactive).

VIOLATION_TOL = 1e-9        # a binary vector violates a bound iff the violation exceeds this
INTEGER_TOL = 1e-9          # absolute tolerance for "scaled data is integer" (plus a few ulps, see _is_integer)
MAX_DECIMALS = 6            # data with at most this many decimals is scaled to integers
MAX_ENUM_BINARIES = 16      # enumerate all binary vectors only up to this many binary variables
MAX_THETA = 0.5             # theta is never larger than this
FIXED_BINARY_THETA = 0.5    # theta for the bounds of a binary variable fixed by its bounds


def _is_integer(y):
    # y is a float; allow absolute 1e-9 plus a few ulps (round-off for large values)
    return abs(y - round(y)) <= INTEGER_TOL + 4.0e-16 * abs(y)


class Theta_Relaxer:

    def __init__(self, m):
        # m is a (cloned) Pyomo model; binary variables must still be binary,
        # i.e., this has to be called before they are made continuous
        self.m = m
        self.fixed_binary_bounds = {}   # v.name -> (lb, ub) for binaries fixed by their bounds
        self.skipped = []               # (constraint name, reason)
        self.stats = None

    def relax(self):
        start = time.time()
        n_found_eq = 0
        n_found_ineq = 0
        n_relaxed = 0
        n_relaxed_eq = 0
        n_relaxed_ineq = 0
        n_no_vars = 0
        n_by_method = {"integer": 0, "decimal": 0, "enumeration": 0}
        thetas = []

        ###### binary variables fixed by their bounds
        for v in self.m.component_data_objects(Var, descend_into=True):
            if v.is_binary():
                fix_value = self._value_fixed_by_bounds(v)
                if fix_value is not None:
                    self.fixed_binary_bounds[v.name] = (fix_value - FIXED_BINARY_THETA, fix_value + FIXED_BINARY_THETA)
                    thetas.append(FIXED_BINARY_THETA)

        ###### constraints that only depend on binary variables
        constraints = list(self.m.component_data_objects(Constraint, active=True, descend_into=True))
        for con in constraints:
            binary_vars = self._binary_only_variables(con)
            if binary_vars is None:
                continue
            if len(binary_vars) == 0:
                n_no_vars += 1
                continue

            lb, ub = con.lb, con.ub
            is_equality = lb is not None and ub is not None and lb == ub
            if is_equality:
                n_found_eq += 1
            else:
                n_found_ineq += 1

            try:
                theta, method = self._compute_theta(con, binary_vars, lb, ub)
            except Exception as e:
                theta, method = None, "error: " + repr(e)
            if theta is None:
                self.skipped.append((con.name, method))
                continue

            new_lb = None if lb is None else lb - theta
            new_ub = None if ub is None else ub + theta
            con.set_value((new_lb, con.body, new_ub))

            n_relaxed += 1
            if is_equality:
                n_relaxed_eq += 1
            else:
                n_relaxed_ineq += 1
            n_by_method[method] += 1
            thetas.append(theta)

        self.stats = {
            "time_theta_prep": time.time() - start,
            "n_relaxed_binary_only_constraints": n_relaxed,
            "n_relaxed_fixed_binaries": len(self.fixed_binary_bounds),
            "n_skipped_constraints": len(self.skipped),
            "min_theta_used": min(thetas) if thetas else None,
            "n_found_equalities": n_found_eq,
            "n_found_inequalities": n_found_ineq,
            "n_relaxed_equalities": n_relaxed_eq,
            "n_relaxed_inequalities": n_relaxed_ineq,
            "n_no_variable_constraints": n_no_vars,
            "n_by_method": n_by_method,
        }
        self._log()
        return self.stats

    ####################################################################################################

    def _value_fixed_by_bounds(self, v):
        # returns f in {0,1} if the bounds of the binary variable v leave only the value f, otherwise None
        lb = v.lb if v.lb is not None else 0
        ub = v.ub if v.ub is not None else 1
        possible = [b for b in (0, 1) if lb - VIOLATION_TOL <= b <= ub + VIOLATION_TOL]
        if len(possible) == 1:
            return possible[0]
        return None

    def _binary_only_variables(self, con):
        # list of the (non-fixed) variables of con if all of them are binary, otherwise None
        binary_vars = []
        for v in identify_variables(con.body, include_fixed=False):
            if not v.is_binary():
                return None
            binary_vars.append(v)
        return binary_vars

    def _compute_theta(self, con, binary_vars, lb, ub):
        # returns (theta, method) with method in {"integer", "decimal", "enumeration"},
        # or (None, reason) if the constraint is not relaxed (documented exception)
        n = len(binary_vars)
        repn = generate_standard_repn(con.body, compute_values=True)

        ###### (a), (b): affine body with integer or decimal data, theta from the lattice of the violations
        theta_lattice = None
        if repn.is_linear():
            data = [float(c) for c in repn.linear_coefs]
            data += [float(b) - float(repn.constant) for b in (lb, ub) if b is not None]
            for p in range(MAX_DECIMALS + 1):
                if all(_is_integer(d * 10 ** p) for d in data):
                    # all violations are integer multiples of 10^-p, hence >= 10^-p if positive
                    theta_lattice = min(MAX_THETA, 0.5 * 10.0 ** (-p))
                    lattice_method = "integer" if p == 0 else "decimal"
                    break
            if theta_lattice is not None and lattice_method == "integer":
                return theta_lattice, "integer"

        ###### (b) refined and (c): enumerate all binary vectors
        if n <= MAX_ENUM_BINARIES:
            theta_enum = self._theta_by_enumeration(con, binary_vars, repn, lb, ub)
            if theta_lattice is not None:
                # the enumerated value is at least the lattice value (up to round-off), take the larger one
                return max(theta_lattice, theta_enum), "decimal"
            return theta_enum, "enumeration"

        if theta_lattice is not None:
            return theta_lattice, "decimal"
        return None, "more than %d binary variables and no integer or decimal data" % MAX_ENUM_BINARIES

    def _theta_by_enumeration(self, con, binary_vars, repn, lb, ub):
        vals = self._body_values(con, binary_vars, repn)
        if np.any(np.isnan(vals)):
            raise ValueError("body is nan for some binary vector")
        violation = np.zeros_like(vals)
        if lb is not None:
            violation = np.maximum(violation, lb - vals)
        if ub is not None:
            violation = np.maximum(violation, vals - ub)
        positive = violation[violation > VIOLATION_TOL]
        if positive.size == 0:
            return MAX_THETA
        return min(MAX_THETA, float(positive.min()) / 2)

    def _body_values(self, con, binary_vars, repn):
        # value of the body for all 2^n binary vectors
        n = len(binary_vars)
        B = ((np.arange(2 ** n)[:, None] >> np.arange(n)[None, :]) & 1).astype(float)
        if repn.nonlinear_expr is None:
            # polynomial of degree <= 2: vectorised
            index = {id(v): j for j, v in enumerate(binary_vars)}
            vals = np.full(2 ** n, float(repn.constant))
            for v, c in zip(repn.linear_vars, repn.linear_coefs):
                vals += float(c) * B[:, index[id(v)]]
            for (v1, v2), c in zip(repn.quadratic_vars, repn.quadratic_coefs):
                vals += float(c) * B[:, index[id(v1)]] * B[:, index[id(v2)]]
            return vals

        # general nonlinear body: evaluate with Pyomo
        old_values = [v.value for v in binary_vars]
        vals = np.empty(2 ** n)
        try:
            for k in range(2 ** n):
                for j, v in enumerate(binary_vars):
                    v.set_value(B[k, j], skip_validation=True)
                vals[k] = value(con.body)
        finally:
            for v, old in zip(binary_vars, old_values):
                v.set_value(old, skip_validation=True)
        return vals

    def _log(self):
        s = self.stats
        print("\nTHETA STEP: relaxed %d binary-only constraints (%d equalities, %d inequalities; theta from: integer data %d, decimal data %d, enumeration %d), "
              "%d binaries fixed by bounds relaxed, %d constraints skipped, min theta = %s, time = %.2f s"
              % (s["n_relaxed_binary_only_constraints"], s["n_relaxed_equalities"], s["n_relaxed_inequalities"],
                 s["n_by_method"]["integer"], s["n_by_method"]["decimal"], s["n_by_method"]["enumeration"],
                 s["n_relaxed_fixed_binaries"], s["n_skipped_constraints"], s["min_theta_used"], s["time_theta_prep"]))
        for name, reason in self.skipped[:20]:
            print("THETA STEP: skipped constraint %s (%s)" % (name, reason))
        if len(self.skipped) > 20:
            print("THETA STEP: ... and %d more skipped constraints" % (len(self.skipped) - 20))
