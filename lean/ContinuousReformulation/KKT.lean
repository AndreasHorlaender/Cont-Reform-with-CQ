import ContinuousReformulation.ConstraintQualifications
import ContinuousReformulation.ClassicalOptimality
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # The KKT conditions `eq:KKT_final` of the mixed-binary problem

Source: `kkt_conditions.tex` of the paper's LaTeX sources. This file only defines the reduced KKT system
and its ingredients. Theorem `theorem:KKT` itself is proved in `KKTTheorem.lean`
along the route of the paper: via the continuous reformulation, Theorems
`theorem:LICQ`--`theorem:ACQ`, and the classical KKT theorem.
-/

noncomputable section
open Set Filter
open scoped Topology BigOperators
set_option linter.unusedSectionVars false

namespace ContinuousReformulation.Problem
variable {C B I J : Type*} [Fintype C] [Fintype B] [Fintype I] [Fintype J]
variable (P : Problem C B I J)

def cdf (x : Space C B) : (C → ℝ) →L[ℝ] ℝ :=
  (P.df x).comp (ContinuousLinearMap.inl ℝ (C → ℝ) (B → ℝ))

def cdg (x : Space C B) (i : I) : (C → ℝ) →L[ℝ] ℝ :=
  (P.dg x i).comp (ContinuousLinearMap.inl ℝ (C → ℝ) (B → ℝ))

def cdh (x : Space C B) (j : J) : (C → ℝ) →L[ℝ] ℝ := P.continuousEqualityRows x j

/-- The conditions in `eq:KKT_final`. The functional stationarity equation is
equivalent to the gradient equation in the paper. -/
def KKT (x : Space C B) (lam : I → ℝ) (μ : J → ℝ) : Prop :=
  x ∈ P.feasible ∧ (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i * P.inequality i x) = 0 ∧
    P.cdf x = (∑ i, lam i • P.cdg x i) + ∑ j, μ j • P.cdh x j

theorem cmfcq_of_clicq {x : Space C B} (hcq : P.CLICQ x) : P.CMFCQ x := by
  classical
  obtain ⟨d, hd⟩ := rows_surjective (P.continuousRows x) hcq
    (Sum.elim (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)))
  refine ⟨hcq.comp Sum.inr Sum.inr_injective, d, ?_, ?_⟩
  · intro j
    exact congrFun hd (Sum.inr j)
  · intro i
    have he : P.dg x i.1 (d, 0) = 1 := congrFun hd (Sum.inl i)
    rw [he]
    norm_num

theorem localMin_fiber {x : Space C B} (hx : x ∈ P.feasible)
    (hm : IsLocalMinOn P.objective P.feasible x) :
    IsLocalMinOn (fun c => P.objective (c, x.2)) (P.fiber x.2) x.1 := by
  exact hm.comp_continuousOn (fun _ hc => hc)
    (continuous_id.prodMk continuous_const).continuousOn hx

theorem hasStrictFDerivAt_fix_binary (x : Space C B) :
    HasStrictFDerivAt (fun c : C → ℝ => (c, x.2))
      (ContinuousLinearMap.inl ℝ (C → ℝ) (B → ℝ)) x.1 := by
  simpa using ((ContinuousLinearMap.inl ℝ (C → ℝ) (B → ℝ)).hasStrictFDerivAt
    (x := x.1)).add_const ((0 : C → ℝ), x.2)

end ContinuousReformulation.Problem
