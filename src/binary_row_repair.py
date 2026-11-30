import time
import numpy as np
from pyomo.environ import Constraint, Var
from pyomo.repn import generate_standard_repn
from theta_relaxer import Theta_Relaxer, VIOLATION_TOL

# Repair of the rounded binary vector before the second solve of CR+ (method "C1A", ipopt_post_theta_repair).
# Optional step, switched on by the seventh command-line argument of main.py; not used by any other method.
#
# After the C-relaxation, the binaries of the solution are rounded (Pre_and_Postprocessor). The rounded vector y
# often violates constraints that only depend on binary variables ("binary-only rows"; the same rows as in
# theta_relaxer.py, with their ORIGINAL bounds, i.e., not relaxed by theta). Here y is repaired by the
# WalkSAT / min-conflicts local search "C1" of the repair experiment (03-code/remarks/repair_alternatives_65_2026_11_19.md,
# function c1_walksat in repair_alternatives_65_2026_11_19/alt65_lib.py):
#   cost    total violation of the binary-only rows
#   moves   single flips of binaries that occur in a violated row
#   step    with probability WALK_PROB a random-walk step (random violated row, random variable of it whose flip moves
#           the row body towards its feasible range), otherwise the best flip (minimal total violation after the flip,
#           ties: smallest Hamming distance to the reference vector, then smallest index); tabu tenure TABU_TENURE steps
#           (aspiration: a flip that gives a new best violation of the restart is allowed)
#   limits  at most FLIPS_FACTOR*|B| flips per restart, N_RESTARTS restarts (seeds 0..N_RESTARTS-1; restart s >= 1 starts
#           from the reference with PERTURB_MIN..PERTURB_MAX random binaries of the binary-only rows flipped),
#           wall-clock cap WALL_CAP over all restarts; stop at the first violation <= VIOLATION_TOL, else the best vector
# Reference vector = rounded vector, all Hamming weights 1.
#
# Only LINEAR binary-only rows are supported. If a binary-only row is nonlinear or the extraction of the rows fails,
# the vector is NOT repaired (the method then behaves exactly like CR+) and the reason is recorded.
#
# Binaries that are fixed by their bounds (Theta_Relaxer._value_fixed_by_bounds) are never flipped (they are not
# listed in the experiment, where no such binary occurred in the 64 instances): their value is a constant in the search.

WALK_PROB = 0.1              # probability of a random-walk step
TABU_TENURE = 10             # a flipped variable is tabu for this many steps
N_RESTARTS = 20              # seeds 0..19
FLIPS_FACTOR = 20            # at most FLIPS_FACTOR*|B| flips per restart
PERTURB_MIN, PERTURB_MAX = 2, 5   # a restart (seed >= 1) flips this many (uniform) binaries of the binary-only rows
WALL_CAP = 40.0              # wall-clock cap (s) of one repair over all restarts
TOL_VIOL = VIOLATION_TOL     # a row is violated iff its violation exceeds this (as in theta_relaxer.py)
MAX_DENSE_ENTRIES = 2 * 10 ** 8   # no repair if (rows x binaries) of the dense matrix exceeds this (1.6 GB); recorded as the reason


class _Rows:
    # linear binary-only rows  lb0 <= A y + c <= ub0  (original bounds)

    def __init__(self, A, c, lb0, ub0):
        self.A, self.c, self.lb0, self.ub0 = A, c, lb0, ub0

    def body(self, y):
        return self.A @ y + self.c

    def viol(self, y):
        b = self.body(y)
        return np.maximum(0.0, np.maximum(self.lb0 - b, b - self.ub0))

    def n_viol(self, y):
        return int(np.sum(self.viol(y) > TOL_VIOL))

    def total_viol(self, y):
        return float(np.sum(self.viol(y)))


def _c1_walksat(rows, ref, weight, maxflips=None, wall_cap=WALL_CAP):
    # Port of c1_walksat (alt65_lib.py). rows: _Rows; ref: reference 0/1 vector (start of restart 0); weight: Hamming weights.
    # Returns dict(y, reached_zero, total_viol, flips (all restarts), restarts_used, seed_success, capped).
    n = len(ref)
    A = rows.A
    nz_any = (A != 0).any(axis=0)                    # binaries that occur in a binary-only row
    nz_idx = np.where(nz_any)[0]
    maxflips = FLIPS_FACTOR * n if maxflips is None else maxflips
    t0 = time.time()
    best_y, best_key = ref.copy(), (rows.total_viol(ref), float(np.sum(weight * (ref != ref))))
    total_flips, used, seed_ok, capped = 0, 0, None, False

    def dist(y):
        return float(np.sum(weight * (y != ref)))

    for seed in range(N_RESTARTS):
        rs = np.random.RandomState(seed)
        used = seed + 1
        y = ref.copy()
        if seed >= 1 and len(nz_idx) > 0:
            k = int(rs.randint(PERTURB_MIN, PERTURB_MAX + 1))
            for j in rs.choice(nz_idx, size=min(k, len(nz_idx)), replace=False):
                y[j] = 1.0 - y[j]
        b = rows.body(y)
        viol = np.maximum(0.0, np.maximum(rows.lb0 - b, b - rows.ub0))
        tot = float(viol.sum())
        d = dist(y)
        tabu_until = np.zeros(n)
        run_best = (tot, d)
        if (tot, d) < best_key:
            best_y, best_key = y.copy(), (tot, d)
        for step in range(1, maxflips + 1):
            if tot <= TOL_VIOL:
                break
            if time.time() - t0 > wall_cap:
                capped = True
                break
            V = np.where(viol > TOL_VIOL)[0]
            if rs.random_sample() < WALK_PROB:
                # random walk: a violated row, a variable of it whose flip moves the row body towards its feasible range
                kk = int(V[rs.randint(len(V))])
                cols = np.nonzero(A[kk])[0]
                need_up = rows.lb0[kk] - b[kk] > TOL_VIOL
                delta = A[kk, cols] * (1.0 - 2.0 * y[cols])
                good = cols[(delta > 0) if need_up else (delta < 0)]
                pool = good if len(good) > 0 else cols
                j = int(pool[rs.randint(len(pool))])
            else:
                cand = np.where((A[V] != 0).any(axis=0))[0]
                nb = b[:, None] + A[:, cand] * (1.0 - 2.0 * y[cand])[None, :]
                nv = (np.maximum(0.0, rows.lb0[:, None] - nb) + np.maximum(0.0, nb - rows.ub0[:, None])).sum(axis=0)
                allowed = (tabu_until[cand] <= step) | (nv < run_best[0] - 1e-12)      # aspiration
                if not allowed.any():
                    allowed = np.ones(len(cand), dtype=bool)
                nva = np.where(allowed, nv, np.inf)
                best = nva.min()
                tie = np.where(nva <= best + 1e-12)[0]
                dd = d + weight[cand[tie]] * np.where(y[cand[tie]] == ref[cand[tie]], 1.0, -1.0)
                j = int(cand[tie[np.argmin(dd)]])           # smallest Hamming distance, then smallest index (argmin takes the first)
            d += weight[j] * (1.0 if y[j] == ref[j] else -1.0)
            b = b + A[:, j] * (1.0 - 2.0 * y[j])
            y[j] = 1.0 - y[j]
            tabu_until[j] = step + TABU_TENURE
            viol = np.maximum(0.0, np.maximum(rows.lb0 - b, b - rows.ub0))
            tot = float(viol.sum())
            total_flips += 1
            if (tot, d) < run_best:
                run_best = (tot, d)
            if (tot, d) < best_key:
                best_y, best_key = y.copy(), (tot, d)
        if tot <= TOL_VIOL:
            seed_ok = seed
            break
        if capped:
            break
    tv = rows.total_viol(best_y)
    return dict(y=best_y, reached_zero=bool(tv <= TOL_VIOL), total_viol=tv, flips=total_flips, restarts_used=used, seed_success=seed_ok, capped=capped)


class Binary_Row_Repairer:

    def __init__(self, mod):
        # mod: instance module (mod.model is only read, never modified: no clone is needed)
        self.mod = mod
        self.reason = None          # why no repair was done, None while the extraction is not tried / succeeded
        self.bin_names = None
        self.rows_full = None       # all linear binary-only rows (for the reported violation counts)
        self.rows_search = None     # rows the local search works on (frozen binaries moved into the constants)
        self.col_of = None

    def repair(self, init_values):
        # init_values: dict name -> value of the model after the C-relaxation, binaries rounded (as passed to Model_Builder).
        # Returns (init_values_new, info); init_values_new is init_values itself if nothing was repaired (no copy),
        # otherwise a copy with the repaired values of the binaries. info: dict with the columns of the result file.
        start = time.time()
        info = {"repair_used": False, "repair_reason": None, "repair_n_bo_rows": None, "repair_n_bo_viol_before": None,
                "repair_n_bo_viol_after": None, "repair_flips": None, "repair_restarts": None, "repair_n_changed": None,
                "time_repair": None}
        try:
            self._extract()
            if self.reason is None:
                new_values = self._search(init_values, info)
            else:
                new_values = init_values
        except Exception as e:
            self.reason = "error: " + repr(e)
            info["repair_used"] = False
            info["repair_n_bo_viol_after"] = info["repair_n_bo_viol_before"]
            new_values = init_values
        info["repair_reason"] = self.reason
        info["time_repair"] = time.time() - start
        if info["repair_used"]:
            print("\nREPAIR STEP: %d binary-only rows, violated before: %d, after: %d, %d flips in %d restart(s), %d binaries changed, time = %.3f s"
                  % (info["repair_n_bo_rows"], info["repair_n_bo_viol_before"], info["repair_n_bo_viol_after"], info["repair_flips"],
                     info["repair_restarts"], info["repair_n_changed"], info["time_repair"]))
        else:
            print("\nREPAIR STEP: no repair (%s), time = %.3f s" % (self.reason, info["time_repair"]))
        return new_values, info

    ####################################################################################################

    def _extract(self):
        # linear binary-only rows with their original bounds; sets self.reason if no repair is possible
        m = self.mod.model
        relaxer = Theta_Relaxer(m)       # only for the detection of the binary-only rows, as in the theta step
        self.bin_names = [v.name for v in m.component_data_objects(Var, descend_into=True) if v.is_binary()]
        self.col_of = {name: j for j, name in enumerate(self.bin_names)}
        fixed_cols = []
        for v in m.component_data_objects(Var, descend_into=True):
            if v.is_binary() and relaxer._value_fixed_by_bounds(v) is not None:
                fixed_cols.append(self.col_of[v.name])
        n = len(self.bin_names)

        cons = []
        for con in m.component_data_objects(Constraint, active=True, descend_into=True):
            binary_vars = relaxer._binary_only_variables(con)
            if binary_vars is None or len(binary_vars) == 0:
                continue
            repn = generate_standard_repn(con.body, compute_values=True)
            if not repn.is_linear():
                self.reason = "nonlinear binary-only row %s" % con.name
                return
            cons.append((con, repn))
        n_rows = len(cons)
        if n_rows * n > MAX_DENSE_ENTRIES:
            self.reason = "too many binary-only rows x binaries (%d x %d)" % (n_rows, n)
            return

        A = np.zeros((n_rows, n))
        c = np.zeros(n_rows)
        lb0 = np.full(n_rows, -np.inf)
        ub0 = np.full(n_rows, np.inf)
        for k, (con, repn) in enumerate(cons):
            for v, a in zip(repn.linear_vars, repn.linear_coefs):
                A[k, self.col_of[v.name]] += float(a)
            c[k] = float(repn.constant)
            if con.lb is not None:
                lb0[k] = float(con.lb)
            if con.ub is not None:
                ub0[k] = float(con.ub)
        self.rows_full = _Rows(A, c, lb0, ub0)
        self.fixed_cols = np.array(fixed_cols, dtype=int)
        self.n_bo_rows = n_rows

    def _search(self, init_values, info):
        n = len(self.bin_names)
        ref = np.array([float(init_values[name]) for name in self.bin_names])
        if not np.all((ref == 0.0) | (ref == 1.0)):
            self.reason = "the rounded vector is not 0/1"
            return init_values
        rows = self.rows_full
        info["repair_n_bo_rows"] = self.n_bo_rows
        info["repair_n_bo_viol_before"] = rows.n_viol(ref)
        info["repair_n_bo_viol_after"] = info["repair_n_bo_viol_before"]
        if info["repair_n_bo_viol_before"] == 0:
            self.reason = "rounded vector satisfies all binary-only rows"
            info["repair_flips"], info["repair_restarts"], info["repair_n_changed"] = 0, 0, 0
            return init_values

        # binaries fixed by their bounds are constants for the search: move their contribution into c and zero their columns
        A, c = rows.A, rows.c
        if len(self.fixed_cols) > 0:
            A = A.copy()
            c = c + A[:, self.fixed_cols] @ ref[self.fixed_cols]
            A[:, self.fixed_cols] = 0.0
        # a row without free binary cannot be repaired: it stays out of the search (violated ones are counted)
        has_free = (A != 0).any(axis=1)
        const_viol = rows.viol(ref)[~has_free]
        n_unrepairable = int(np.sum(const_viol > TOL_VIOL))
        if n_unrepairable > 0:
            self.reason = "%d violated binary-only rows contain no free binary" % n_unrepairable
            return init_values
        search_rows = _Rows(A[has_free], c[has_free], rows.lb0[has_free], rows.ub0[has_free])

        res = _c1_walksat(search_rows, ref, np.ones(n))
        y = res["y"]
        info["repair_used"] = True
        info["repair_n_bo_viol_after"] = rows.n_viol(y)
        info["repair_flips"] = res["flips"]
        info["repair_restarts"] = res["restarts_used"]
        info["repair_n_changed"] = int(np.sum(y != ref))
        if res["capped"]:
            self.reason = "wall cap of %.0f s reached" % WALL_CAP
        elif not res["reached_zero"]:
            self.reason = "no binary vector with violation 0 found (best vector used)"
        new_values = dict(init_values)
        for name, val in zip(self.bin_names, y):
            new_values[name] = float(val)
        return new_values
