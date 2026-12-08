import ContinuousReformulation.MultiplierElimination
import ContinuousReformulation.ClassicalKKT
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Theorem `theorem:KKT`, along the route of the paper

The proof in the paper:
1. A local minimizer of `prob:MBNLP` is a local minimizer of the continuous
   reformulation `prob:MBNLP_ref` (same feasible set, same objective).
2. By Theorems `theorem:LICQ`, `theorem:MFCQ`, and `theorem:ACQ`, the
   reformulation satisfies LICQ, MFCQ, or ACQ at that point.
3. The classical KKT theorem for `prob:MBNLP_ref` gives multipliers
   `λ`, `μ`, `ρ` satisfying `eq:KKT_stationarity` and `eq:KKT_compl`.
4. Dropping the binary multipliers `ρ` gives `eq:KKT_final`.

Here `prob:MBNLP_ref` is the smooth program `Problem.reformulation`, with
equality constraints indexed by `J ⊕ B`, and its CQs and KKT system are those of
the general `NLP` structure. They are shown to agree with the CQs of the
reformulation in `Model.lean`, which Theorems 3.1–3.3 are about.
-/

noncomputable section
open Set Filter
open scoped Topology BigOperators
set_option linter.unusedSectionVars false

namespace ContinuousReformulation.Problem
variable {C B I J : Type*} [Fintype C] [Fintype B] [Fintype I] [Fintype J]
variable (P : Problem C B I J)

/-- The binary constraint `x_i (1 - x_i) = 0` of `bin_ref`. -/
def binaryConstraint (b : B) (y : Space C B) : ℝ := y.2 b * (1 - y.2 b)

theorem contDiff_binaryConstraint (b : B) : ContDiff ℝ 1 (binaryConstraint (C := C) b) := by
  have hl : ContDiff ℝ 1 (fun y : Space C B => y.2 b) :=
    ((ContinuousLinearMap.proj b : (B → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ (C → ℝ) (B → ℝ))).contDiff
  exact hl.mul (contDiff_const.sub hl)

/-- Problem `prob:MBNLP_ref` as a smooth nonlinear program. -/
def reformulation : NLP (Space C B) I (J ⊕ B) where
  objective := P.objective
  inequality := P.inequality
  equality := Sum.elim P.equality binaryConstraint

theorem reformulation_feasible :
    P.reformulation.feasible = P.reformulatedFeasible := by
  ext x
  simp only [NLP.feasible, reformulatedFeasible, reformulation, mem_ofPred_eq,
    Sum.forall, Sum.elim_inl, Sum.elim_inr, binaryConstraint]

theorem reformulation_dh_inr (x : Space C B) (b : B) :
    P.reformulation.dh x (Sum.inr b) = P.binaryRow x b :=
  (P.hasFDerivAt_binary x b).fderiv

theorem reformulation_dh (x : Space C B) :
    P.reformulation.dh x = P.reformulatedEqualityRows x := by
  funext j
  cases j with
  | inl j => rfl
  | inr b => exact P.reformulation_dh_inr x b

theorem reformulation_activeRows (x : Space C B) :
    P.reformulation.activeRows x =
      P.reformulatedRows x ∘ (Equiv.sumAssoc (P.Active x) J B).symm := by
  funext r
  rcases r with i | j | b
  · rfl
  · rfl
  · exact P.reformulation_dh_inr x b

/-- LICQ of the smooth program is LICQ of `prob:MBNLP_ref` as in `Model.lean`. -/
theorem reformulation_licq_iff (x : Space C B) :
    P.reformulation.LICQ x ↔ P.LICQ x := by
  rw [NLP.LICQ, reformulation_activeRows, LICQ]
  exact linearIndependent_equiv (Equiv.sumAssoc (P.Active x) J B).symm

theorem reformulation_mfcq_iff (x : Space C B) :
    P.reformulation.MFCQ x ↔ P.MFCQ x := by
  rw [NLP.MFCQ, reformulation_dh, MFCQ]
  rfl

theorem reformulation_linearizedCone (x : Space C B) :
    P.reformulation.linearizedCone x = P.linearizedCone x := by
  ext d
  simp only [NLP.linearizedCone, linearizedCone, mem_ofPred_eq, reformulation_dh,
    Sum.forall, reformulatedEqualityRows, Sum.elim_inl, Sum.elim_inr]
  rfl

theorem reformulation_acq_iff (x : Space C B) :
    P.reformulation.ACQ x ↔ P.ACQ x := by
  rw [NLP.ACQ, reformulation_feasible, reformulation_linearizedCone, ACQ]

/-- The KKT system of `prob:MBNLP_ref` is `ReformulatedKKT`, with `μ` and `ρ`
the equality multipliers of `h` and of the binary equations `bin_ref`. -/
theorem reformulatedKKT_of_kkt {x : Space C B} {lam : I → ℝ} {ν : J ⊕ B → ℝ}
    (hk : P.reformulation.KKT x lam ν) :
    P.ReformulatedKKT x lam (ν ∘ Sum.inl) (ν ∘ Sum.inr) := by
  obtain ⟨hx, hdual, hcomp, hstat⟩ := hk
  refine ⟨P.reformulation_feasible ▸ hx, hdual, hcomp, ?_⟩
  rw [reformulation_dh, Fintype.sum_sum_type, ← add_assoc] at hstat
  exact hstat

/-- **Paper Theorem `theorem:KKT`**, proved as in the paper: through the continuous
reformulation, Theorems `theorem:LICQ`--`theorem:ACQ`, the classical KKT theorem,
and the elimination of the binary multipliers. -/
theorem kkt {x : Space C B} (hx : x ∈ P.feasible)
    (hm : IsLocalMinOn P.objective P.feasible x)
    (hf : ContDiff ℝ 1 P.objective)
    (hg : ∀ i, ContDiff ℝ 1 (P.inequality i))
    (hh : ∀ j, ContDiff ℝ 1 (P.equality j))
    (hcq : P.CACQ x ∨ P.CMFCQ x ∨ P.CLICQ x) :
    ∃ (lam : I → ℝ) (μ : J → ℝ), P.KKT x lam μ := by
  -- Step 1: `x` is a local minimizer of the reformulation.
  have hx2 : x ∈ P.reformulation.feasible := by
    rw [reformulation_feasible, ← feasible_eq_reformulated]
    exact hx
  have hm2 : IsLocalMinOn P.reformulation.objective P.reformulation.feasible x := by
    rw [reformulation_feasible]
    exact (P.localMin_iff_reformulated x).mp hm
  -- Step 2: Theorems 3.1–3.3.
  have hcq2 : P.reformulation.ACQ x ∨ P.reformulation.MFCQ x ∨
      P.reformulation.LICQ x := by
    rcases hcq with h | h | h
    · exact Or.inl ((P.reformulation_acq_iff x).mpr (P.acq_of_cacq hx h))
    · exact Or.inr (Or.inl ((P.reformulation_mfcq_iff x).mpr (P.mfcq_of_cmfcq hx h)))
    · exact Or.inr (Or.inr ((P.reformulation_licq_iff x).mpr (P.licq_of_clicq hx h)))
  -- Step 3: the classical KKT theorem for the reformulation.
  obtain ⟨lam, ν, hk⟩ := P.reformulation.kkt hx2 hm2 hf hg
    (fun j => by
      cases j with
      | inl j => exact hh j
      | inr b => exact contDiff_binaryConstraint b)
    hcq2
  -- Step 4: eliminate the binary multipliers `ρ`.
  exact ⟨lam, ν ∘ Sum.inl, (P.kkt_iff_exists_reformulatedKKT lam _).mpr
    ⟨ν ∘ Sum.inr, P.reformulatedKKT_of_kkt hk⟩⟩

end ContinuousReformulation.Problem
