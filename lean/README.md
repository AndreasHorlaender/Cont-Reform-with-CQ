# Continuous reformulation of mixed-binary nonlinear programs

Lean 4 formalization of **A Continuous Reformulation for MBNLPs Satisfying
Constraint Qualifications**, by Andreas Horländer, Martin Schmidt, and
Johannes Thürauf, using the LaTeX sources in `../paper/` as of 8 December 2026.

All four numbered theorems are proved. Theorem `theorem:KKT` is proved along
the route of the paper: through the continuous reformulation, Theorems
`theorem:LICQ`--`theorem:ACQ`, the classical KKT theorem (proved here for general
smooth NLPs), and elimination of the binary multipliers. Every mathematical claim
of the remarks is also formalized: the MPCC obstruction (`remark:novelty_ref`),
binary-only constraints and their relaxation (`remark:binary_only`), the
continuous-subproblem interpretation and the exclusion argument after
`theorem:KKT`, the bounded-integer extension, and the GDP reformulation
(`remark:GDP`) end to end. The numerical experiments and literature/novelty
discussion are empirical or expository material and are not represented as
theorem assertions.

## Build and audit

Lean and mathlib are pinned to **v4.34.0**. `lake-manifest.json` locks the dependency
commits. From this directory:

```sh
lake build
lake env lean Audit.lean
```

On a fresh machine, run `lake exe cache get` first to download the matching
mathlib compiled cache. The existing local installation uses its already cached
dependencies; `.lake/` is ignored by Git.

`lake build` builds both the formalization and the axiom audit. The audit checks
every theorem in the project namespace, including transitive dependencies, and
rejects any axiom other than `propext`, `Classical.choice`, and `Quot.sound`.
There are no proof placeholders or postulated optimization theorems.

## Paper-to-Lean map

Names below omit the `ContinuousReformulation` namespace prefix.

| Paper location | Lean declaration | Module |
| --- | --- | --- |
| `prob:MBNLP`, `prob:MBNLP_ref` | `Problem.feasible`, `Problem.reformulatedFeasible`, `Problem.feasible_eq_reformulated` | `Model` |
| `definition:C-CQ` | `Problem.CLICQ`, `Problem.CMFCQ`, `Problem.CACQ` | `Model` |
| `remark:novelty_ref`: MPCC bounds are redundant, LICQ/MFCQ fail at every feasible point | `Problem.mpcc`, `Problem.mpcc_feasible`, `Problem.mpcc_not_licq`, `Problem.mpcc_not_mfcq` | `MPCC` |
| `theorem:LICQ` | `Problem.licq_of_clicq` | `ConstraintQualifications` |
| `theorem:MFCQ` | `Problem.mfcq_of_cmfcq` | `ConstraintQualifications` |
| `theorem:ACQ` | `Problem.acq_of_cacq` | `ConstraintQualifications` |
| `T_C(x̂)`, `T(x̂)` as sequential cones with `uˡ ↘ 0`; equal to mathlib's cone | `paperTangentCone`, `posTangentConeAt_eq_paper`, `posTangentConeAt_eq_seq`, `Problem.cacq_iff_paper`, `Problem.acq_iff_paper` | `TangentConeSequences` |
| Tangent/linearized cone identities | `Problem.tangentCone_eq`, `Problem.linearizedCone_eq`, `Problem.acq_iff_cacq` | `ConstraintQualifications` |
| `remark:binary_only`: C-LICQ/C-MFCQ obstructions | `Problem.not_clicq_cmfcq_of_constant_fiber`, `Problem.not_clicq_of_zero_row`, `Problem.not_cmfcq_of_zero_active_inequality`, `Problem.not_cmfcq_of_zero_equality` | `BinaryOnly` |
| `remark:binary_only`: LICQ/MFCQ obstructions | `Problem.not_licq_of_zero_continuous_row`, `Problem.not_mfcq_of_zero_active_inequality`, `Problem.not_mfcq_of_zero_equality` | `BinaryOnly` |
| `remark:binary_only`: binary-only constraints do not affect C-ACQ | `Problem.cacq_addConstraints_iff`, `Problem.cacq_addInequalities_iff` | `BinaryOnly` |
| `remark:binary_only`: relaxation margin, same binary vectors, inactivity | `exists_binary_gap`, `relaxed_inequality_iff`, `relaxed_equality_iff`, `relaxed_inequality_inactive`, `relaxed_equality_inactive` | `BinaryOnly` |
| `remark:binary_only`: inactive constraints do not affect C-LICQ/C-MFCQ | `Problem.clicq_addInequalities_iff`, `Problem.cmfcq_addInequalities_iff` | `BinaryOnly` |
| Classical KKT theorem under ACQ, MFCQ, or LICQ (used in the proof of `theorem:KKT`) | `NLP.kkt` | `ClassicalKKT` |
| `prob:MBNLP_ref` as a smooth NLP; its CQs are those of Theorems 3.1–3.3 | `Problem.reformulation`, `reformulation_licq_iff`, `reformulation_mfcq_iff`, `reformulation_acq_iff` | `KKTTheorem` |
| `eq:KKT_stationarity`, `eq:KKT_final` | `Problem.kkt_iff_exists_reformulatedKKT`, `Problem.binaryMultipliers`, `Problem.reformulatedKKT_of_kkt` | `MultiplierElimination`, `KKTTheorem` |
| `theorem:KKT` (paper's proof route) | `Problem.kkt` | `KKTTheorem` |
| Remark after `theorem:KKT`: continuous subproblems, their CQs are the C-CQs, KKT system is the collection of subproblem KKT systems | `Problem.subproblem`, `subproblem_licq_iff`, `subproblem_mfcq_iff`, `subproblem_acq_iff`, `kkt_iff_subproblem` | `Subproblems` |
| Same remark: subproblem minimizers are MBNLP minimizers; exclusion argument | `Problem.localMin_of_subproblem`, `Problem.kkt_of_subproblem_localMin`, `Problem.excluded_assignment` | `Subproblems` |
| Same remark: bounded-integer extension, encoding facts | `bounded_int_binary_encoding`, `integer_interval_binary_encoding`, `integer_interval_iff_encoding`, `exists_encoding_above_upper`, `relaxed_bound_iff`, `relaxed_bound_inactive` | `BinaryEncoding` |
| Same remark: `theorem:KKT` for bounded mixed-integer problems via binary expansion | `IntProblem.encoded`, `IntProblem.encoded_feasible_iff`, `IntProblem.localMin_encoded`, `IntProblem.kkt` | `IntegerExtension` |
| `remark:GDP`: selector relaxation and unique selection | `GDP.selector_sum_eq_one`, `GDP.unique_selector`, `GDP.selector_bounds_inactive` | `GDP` |
| `prob:GDP_ref` as an instance of `prob:MBNLP`, slacks with coefficient `1 - x_i` | `GDPRef.Data.ref`, `GDPRef.Data.selected` | `GDPReformulation` |
| `remark:GDP`: feasible projection/lifting | `GDP.feasible_iff_exists_slacks`, `GDPRef.Data.ref_feasible_iff` | `GDP`, `GDPReformulation` |
| `remark:GDP`: C-CQ of the selected disjunct implies C-CQ of `prob:GDP_ref` | `GDPRef.Data.cclicq`, `ccmfcq`, `ccacq` | `GDPReformulation` |
| `remark:GDP`, final claim: LICQ/MFCQ/ACQ for `prob:GDP_ref` | `GDPRef.Data.licq`, `mfcq`, `acq` | `GDPReformulation` |
| General independent-slack extensions (supplementary, not needed for the above) | `SlackExtension.licq_preserved`, `mfcq_preserved`, `acq_preserved`, `tangentCone_eq` | `SlackExtension` |

`prob:GDP_ref` is formalized literally: continuous variables `(x_C, ξ, η)`,
binary variables `x_B`, the disjunct constraints `g^i_k(x) + (1 - x_i) ξ^i_k ≥ 0`
and `h^i_k(x) + (1 - x_i) η^i_k = 0` with variable coefficients, and the two
selector bounds. The disjunct constraints may depend on all original variables,
and the constraint index types may differ between disjuncts. The CQ results
assume only differentiability of the disjunct constraints at the point.

## Mathematical representation

- `Space C B` is `(C → ℝ) × (B → ℝ)`, with arbitrary finite index types, including
  empty types. This encodes the paper's partition of continuous/binary coordinates.
- Constraints use the paper's sign convention `g ≥ 0`.
- Differentials are mathlib Fréchet derivatives. Row rank is expressed as linear
  independence of continuous linear functionals. Restriction to `(d_C, 0)` gives
  the continuous-variable differentials, without choosing a matrix basis.
- Tangent cones use mathlib's positive/Bouligand tangent cone. At feasible points
  it is proved equal to the paper's sequential cone with `xˡ ∈ S`, `xˡ → x̂`,
  `uˡ ↘ 0` strictly decreasing and positive, `(xˡ - x̂)/uˡ → d`, and also to the
  variant without monotonicity (`TangentConeSequences`); so C-ACQ and ACQ are
  exactly the paper's conditions.
- The bounded mixed-integer extension (`IntegerExtension`) encodes each integer
  variable with `K_j` bits, `2^{K_j} > upper_j - lower_j`. The encoded MBNLP keeps
  the bound `lower_j + ∑ 2^k b_{j,k} ≤ upper_j`, relaxed by `θ ∈ (0, 1)`: without
  it the encoding can represent integers above `upper_j`
  (`exists_encoding_above_upper`), and relaxed it is never active. This
  constraint is a modelling choice of the formalization; the paper leaves the
  encoding implicit.
- The three CQ transfer theorems are algebraic/geometric and need no extra
  smoothness premise. `Problem.kkt` explicitly assumes the paper's continuously
  differentiable objective and constraints and exactly its three alternative CQs.
- `Problem.kkt` follows the paper: it applies the classical theorem `NLP.kkt`
  to `Problem.reformulation` (problem `prob:MBNLP_ref`, equalities indexed by
  `J ⊕ B`) after Theorems 3.1–3.3, and then eliminates `ρ`. Statements about the
  CQs of `Problem.reformulation` are proved equivalent to `Problem.LICQ`,
  `Problem.MFCQ`, and `Problem.ACQ`, so the theorems of the paper are used as
  stated rather than restated.
- `Problem.KKT` includes primal feasibility, nonnegative inequality multipliers,
  complementarity, and the continuous stationarity equation as an equality of
  functionals. `ReformulatedKKT` uses the full stationarity equation. Their
  equivalence includes the explicit residual formula for the binary multipliers.
- The classical KKT ingredients are proved here: Farkas, surjectivity from row
  independence, equality-manifold curves, first-order necessity under MFCQ and
  ACQ, and the classical KKT theorem itself (`NLP.kkt`) for an arbitrary smooth
  NLP on a finite-dimensional real normed space. No classical KKT theorem is
  added as an axiom or hypothesis.
- The MPCC reformulation of `remark:novelty_ref` is `prob:MBNLP_ref` with the
  additional inequalities `x_i ≥ 0` and `1 - x_i ≥ 0`; its failure of LICQ and
  MFCQ needs at least one binary variable, which is a hypothesis.

The slack-extension results are stated for arbitrary normed real base spaces and
arbitrary base feasible sets, with precisely the stated differentiability/CQ
assumptions. In particular, the ACQ result does not assume MFCQ or LICQ.

## Provenance

`source-manifest.json` records manuscript hashes, repository revision, and exact
dependency versions. `RESEARCH_LOG.md` records the mathematical review and the
verification procedure. `NOTICE.md` identifies the two adapted Optlib modules
and their Apache-2.0 license. Other modules are specific to this formalization.
