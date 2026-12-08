import ContinuousReformulation.KKTTheorem

/-! # Continuous subproblems for fixed binary assignments

Source: the remark after `theorem:KKT` in `kkt_conditions.tex` of the paper's LaTeX sources.

* `subproblem b` is the NLP in the continuous variables obtained by fixing
  `x_B = b`. Its LICQ, MFCQ, and ACQ at `c` are exactly C-LICQ, C-MFCQ, and
  C-ACQ at `(c, b)` (`subproblem_licq_iff`, `subproblem_mfcq_iff`,
  `subproblem_acq_iff`).
* The system `eq:KKT_final` at `(c, b)` is the KKT system of `subproblem b`
  at `c` together with binary feasibility of `b` (`kkt_iff_subproblem`); so it
  is the collection of the KKT systems of all continuous subproblems.
* A local minimizer of a subproblem with a feasible binary assignment is a local
  minimizer of `prob:MBNLP` (`localMin_of_subproblem`).
* Hence the KKT conditions exclude a feasible binary assignment only if every
  local minimizer of its subproblem violates all three CQs (`excluded_assignment`).
-/

noncomputable section
open Set Filter
open scoped Topology BigOperators
set_option linter.unusedSectionVars false

namespace ContinuousReformulation.Problem
variable {C B I J : Type*} [Fintype C] [Fintype B] [Fintype I] [Fintype J]
variable (P : Problem C B I J)

/-- The continuous NLP obtained from `prob:MBNLP` by fixing `x_B = b`. -/
def subproblem (b : B → ℝ) : NLP (C → ℝ) I J where
  objective := fun c => P.objective (c, b)
  inequality := fun i c => P.inequality i (c, b)
  equality := fun j c => P.equality j (c, b)

theorem mem_feasible_iff (c : C → ℝ) (b : B → ℝ) :
    (c, b) ∈ P.feasible ↔ Binary b ∧ c ∈ (P.subproblem b).feasible := by
  simp only [feasible, NLP.feasible, subproblem, mem_ofPred_eq]
  tauto

theorem subproblem_feasible {b : B → ℝ} (hb : Binary b) :
    (P.subproblem b).feasible = P.fiber b := by
  ext c
  change c ∈ (P.subproblem b).feasible ↔ (c, b) ∈ P.feasible
  rw [mem_feasible_iff]
  tauto

/-- The derivative of a function with fixed binary argument is the restriction
of its derivative to continuous directions. -/
theorem fderiv_fix {φ : Space C B → ℝ} {c : C → ℝ} {b : B → ℝ}
    (hφ : DifferentiableAt ℝ φ (c, b)) :
    fderiv ℝ (fun c' => φ (c', b)) c =
      (fderiv ℝ φ (c, b)).comp (ContinuousLinearMap.inl ℝ (C → ℝ) (B → ℝ)) :=
  (hφ.hasFDerivAt.comp c (hasStrictFDerivAt_fix_binary (c, b)).hasFDerivAt).fderiv

section Derivatives
variable {P} {c : C → ℝ} {b : B → ℝ}
  (hg : ∀ i, DifferentiableAt ℝ (P.inequality i) (c, b))
  (hh : ∀ j, DifferentiableAt ℝ (P.equality j) (c, b))
include hg hh

theorem subproblem_dg : (P.subproblem b).dg c = P.cdg (c, b) := by
  funext i
  exact fderiv_fix (hg i)

theorem subproblem_dh : (P.subproblem b).dh c = P.cdh (c, b) := by
  funext j
  exact fderiv_fix (hh j)

/-- LICQ of the continuous subproblem is C-LICQ. -/
theorem subproblem_licq_iff : (P.subproblem b).LICQ c ↔ P.CLICQ (c, b) := by
  have he : (P.subproblem b).activeRows c = P.continuousRows (c, b) := by
    funext r
    cases r with
    | inl i => exact congrFun (subproblem_dg hg hh) i.1
    | inr j => exact congrFun (subproblem_dh hg hh) j
  rw [NLP.LICQ, he, CLICQ]
  exact Iff.rfl

/-- MFCQ of the continuous subproblem is C-MFCQ. -/
theorem subproblem_mfcq_iff : (P.subproblem b).MFCQ c ↔ P.CMFCQ (c, b) := by
  rw [NLP.MFCQ, subproblem_dh hg hh, subproblem_dg hg hh, CMFCQ]
  rfl

theorem subproblem_linearizedCone :
    (P.subproblem b).linearizedCone c = P.continuousLinearizedCone (c, b) := by
  ext d
  rw [NLP.linearizedCone, subproblem_dh hg hh, subproblem_dg hg hh]
  rfl

/-- ACQ of the continuous subproblem is C-ACQ. -/
theorem subproblem_acq_iff (hb : Binary b) :
    (P.subproblem b).ACQ c ↔ P.CACQ (c, b) := by
  rw [NLP.ACQ, subproblem_feasible P hb, subproblem_linearizedCone hg hh, CACQ]

/-- `eq:KKT_final` at `(c, b)` is the KKT system of the subproblem for `b`,
together with binary feasibility of `b`. -/
theorem kkt_iff_subproblem (hf : DifferentiableAt ℝ P.objective (c, b))
    (lam : I → ℝ) (μ : J → ℝ) :
    P.KKT (c, b) lam μ ↔ Binary b ∧ (P.subproblem b).KKT c lam μ := by
  have hdf : (P.subproblem b).df c = P.cdf (c, b) := fderiv_fix hf
  rw [KKT, NLP.KKT, hdf, subproblem_dg hg hh, subproblem_dh hg hh, mem_feasible_iff]
  simp only [subproblem]
  tauto

end Derivatives

/-- Binary vectors are isolated: near a feasible point, every feasible point
has the same binary part. -/
theorem eventually_binary_eq {x : Space C B} (hx : x ∈ P.feasible) :
    ∀ᶠ y in 𝓝[P.feasible] x, y.2 = x.2 := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x one_pos)] with y hy hball
  funext k
  apply binary_eq_of_close (hy.2.2 k) (hx.2.2 k)
  rw [Metric.mem_ball, dist_eq_norm] at hball
  have h1 : ‖(y - x).2 k‖ ≤ ‖y - x‖ := (norm_le_pi_norm _ k).trans (norm_snd_le _)
  simpa [Real.norm_eq_abs] using h1.trans_lt hball

/-- A local minimizer of the subproblem for a binary assignment is a local
minimizer of `prob:MBNLP`. -/
theorem localMin_of_subproblem {c : C → ℝ} {b : B → ℝ} (hb : Binary b)
    (hc : c ∈ (P.subproblem b).feasible)
    (hm : IsLocalMinOn (P.subproblem b).objective (P.subproblem b).feasible c) :
    IsLocalMinOn P.objective P.feasible (c, b) := by
  have hx : (c, b) ∈ P.feasible := (P.mem_feasible_iff c b).mpr ⟨hb, hc⟩
  have hnear := P.eventually_binary_eq hx
  have ht : Tendsto Prod.fst (𝓝[P.feasible] (c, b)) (𝓝[(P.subproblem b).feasible] c) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_fst.tendsto (c, b)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hnear] with y hy h2
    have hy' : y = (y.1, b) := Prod.ext rfl h2
    rw [hy'] at hy
    exact ((P.mem_feasible_iff y.1 b).mp hy).2
  have hm' := ht.eventually
    (p := fun c' => (P.subproblem b).objective c ≤ (P.subproblem b).objective c') hm
  filter_upwards [hm', hnear] with y hy h2
  have hy' : y = (y.1, b) := Prod.ext rfl h2
  rw [hy']
  exact hy

/-- `theorem:KKT` applied to a local minimizer of a continuous subproblem. -/
theorem kkt_of_subproblem_localMin {c : C → ℝ} {b : B → ℝ} (hb : Binary b)
    (hc : c ∈ (P.subproblem b).feasible)
    (hm : IsLocalMinOn (P.subproblem b).objective (P.subproblem b).feasible c)
    (hf : ContDiff ℝ 1 P.objective)
    (hg : ∀ i, ContDiff ℝ 1 (P.inequality i))
    (hh : ∀ j, ContDiff ℝ 1 (P.equality j))
    (hcq : (P.subproblem b).ACQ c ∨ (P.subproblem b).MFCQ c ∨ (P.subproblem b).LICQ c) :
    ∃ (lam : I → ℝ) (μ : J → ℝ), P.KKT (c, b) lam μ := by
  have hdg : ∀ i, DifferentiableAt ℝ (P.inequality i) (c, b) :=
    fun i => (hg i).differentiable one_ne_zero _
  have hdh : ∀ j, DifferentiableAt ℝ (P.equality j) (c, b) :=
    fun j => (hh j).differentiable one_ne_zero _
  apply P.kkt ((P.mem_feasible_iff c b).mpr ⟨hb, hc⟩) (P.localMin_of_subproblem hb hc hm)
    hf hg hh
  rcases hcq with h | h | h
  · exact Or.inl ((subproblem_acq_iff hdg hdh hb).mp h)
  · exact Or.inr (Or.inl ((subproblem_mfcq_iff hdg hdh).mp h))
  · exact Or.inr (Or.inr ((subproblem_licq_iff hdg hdh).mp h))

/-- The exclusion statement of the remark: if no point with binary part `b`
satisfies `eq:KKT_final`, then every local minimizer of the subproblem for `b`
violates ACQ, MFCQ, and LICQ (equivalently C-ACQ, C-MFCQ, and C-LICQ). -/
theorem excluded_assignment {b : B → ℝ} (hb : Binary b)
    (hf : ContDiff ℝ 1 P.objective)
    (hg : ∀ i, ContDiff ℝ 1 (P.inequality i))
    (hh : ∀ j, ContDiff ℝ 1 (P.equality j))
    (hex : ∀ c lam μ, ¬P.KKT (c, b) lam μ) {c : C → ℝ}
    (hc : c ∈ (P.subproblem b).feasible)
    (hm : IsLocalMinOn (P.subproblem b).objective (P.subproblem b).feasible c) :
    ¬((P.subproblem b).ACQ c ∨ (P.subproblem b).MFCQ c ∨ (P.subproblem b).LICQ c) := by
  intro hcq
  obtain ⟨lam, μ, hk⟩ := P.kkt_of_subproblem_localMin hb hc hm hf hg hh hcq
  exact hex c lam μ hk

end ContinuousReformulation.Problem
