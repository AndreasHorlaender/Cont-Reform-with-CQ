import ContinuousReformulation.ConstraintQualifications

/-! # The classic MPCC reformulation violates LICQ and MFCQ

Source: `remark:novelty_ref` in `problem_statement.tex` of the paper's LaTeX sources. The MPCC
reformulation is `prob:MBNLP_ref` with the additional bounds `0 ≤ x_i ≤ 1`,
`i ∈ B`. It is encoded as a `Problem` with these bounds as extra inequalities;
its `Problem.LICQ` and `Problem.MFCQ` then include the binary equations
`bin_ref`, i.e., they are LICQ and MFCQ of the MPCC reformulation.
The bounds are redundant (`mpcc_feasible`), and at every feasible point
LICQ and MFCQ fail as soon as there is a binary variable.
-/

noncomputable section
open Set
set_option linter.unusedSectionVars false

namespace ContinuousReformulation.Problem
variable {C B I J : Type*} [Fintype C] [Fintype B] [Fintype I] [Fintype J]
variable (P : Problem C B I J)

/-- `prob:MBNLP` with the bounds `x_i ≥ 0` and `1 - x_i ≥ 0` for `i ∈ B`. -/
def mpcc : Problem C B (I ⊕ (B ⊕ B)) J where
  objective := P.objective
  inequality := Sum.elim P.inequality
    (Sum.elim (fun b y => y.2 b) (fun b y => 1 - y.2 b))
  equality := P.equality

/-- The bounds are redundant. -/
theorem mpcc_feasible : P.mpcc.feasible = P.feasible := by
  ext x
  constructor
  · rintro ⟨hg, hh, hb⟩
    exact ⟨fun i => hg (Sum.inl i), hh, hb⟩
  · rintro ⟨hg, hh, hb⟩
    refine ⟨?_, hh, hb⟩
    rintro (i | b | b)
    · exact hg i
    · change 0 ≤ x.2 b
      rcases hb b with h | h <;> norm_num [h]
    · change 0 ≤ 1 - x.2 b
      rcases hb b with h | h <;> norm_num [h]

/-- The projection onto a binary coordinate. -/
def binaryCoord (b : B) : Space C B →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj b : (B → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.snd ℝ (C → ℝ) (B → ℝ))

theorem mpcc_dg_lower (x d : Space C B) (b : B) :
    P.mpcc.dg x (Sum.inr (Sum.inl b)) d = d.2 b := by
  have h := (binaryCoord (C := C) b).hasFDerivAt (x := x)
  rw [dg, show P.mpcc.inequality (Sum.inr (Sum.inl b)) = ⇑(binaryCoord b) from rfl,
    h.fderiv]
  rfl

theorem mpcc_dg_upper (x d : Space C B) (b : B) :
    P.mpcc.dg x (Sum.inr (Sum.inr b)) d = -d.2 b := by
  have h := (hasFDerivAt_const (1 : ℝ) x).sub ((binaryCoord (C := C) b).hasFDerivAt (x := x))
  rw [dg, show P.mpcc.inequality (Sum.inr (Sum.inr b)) =
    (fun _ => (1 : ℝ)) - ⇑(binaryCoord b) from rfl, h.fderiv]
  simp [binaryCoord]

/-- At a feasible point, one bound of every binary variable is active, and its
gradient coincides with the gradient of the binary equation `bin_ref`. -/
theorem mpcc_active_bound {x : Space C B} (hx : x ∈ P.feasible) (b : B) :
    ∃ i : P.mpcc.Active x, ∀ d, P.mpcc.dg x i.1 d = P.mpcc.binaryRow x b d := by
  rcases hx.2.2 b with h | h
  · refine ⟨⟨Sum.inr (Sum.inl b), h⟩, fun d => ?_⟩
    rw [mpcc_dg_lower, binaryRow_apply, h]
    ring
  · refine ⟨⟨Sum.inr (Sum.inr b), by change 1 - x.2 b = 0; rw [h]; norm_num⟩,
      fun d => ?_⟩
    rw [mpcc_dg_upper, binaryRow_apply, h]
    ring

/-- `remark:novelty_ref`: the MPCC reformulation violates LICQ at every feasible
point, provided that there is a binary variable. -/
theorem mpcc_not_licq {x : Space C B} (hx : x ∈ P.feasible) (b : B) :
    ¬P.mpcc.LICQ x := by
  intro hcq
  obtain ⟨i, hi⟩ := P.mpcc_active_bound hx b
  have he : P.mpcc.reformulatedRows x (Sum.inl (Sum.inl i)) =
      P.mpcc.reformulatedRows x (Sum.inr b) := by
    exact ContinuousLinearMap.ext fun d => hi d
  exact Sum.inl_ne_inr (hcq.injective he)

/-- `remark:novelty_ref`: the MPCC reformulation violates MFCQ at every feasible
point, provided that there is a binary variable. -/
theorem mpcc_not_mfcq {x : Space C B} (hx : x ∈ P.feasible) (b : B) :
    ¬P.mpcc.MFCQ x := by
  rintro ⟨_, d, he, hg⟩
  obtain ⟨i, hi⟩ := P.mpcc_active_bound hx b
  have hb : P.mpcc.binaryRow x b d = 0 := he (Sum.inr b)
  have hp := hg i
  rw [hi, hb] at hp
  exact lt_irrefl 0 hp

end ContinuousReformulation.Problem
