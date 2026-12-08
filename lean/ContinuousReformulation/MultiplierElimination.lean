import ContinuousReformulation.KKT

/-! # Elimination of the binary-equality multipliers

Source: `eq:KKT_stationarity`, `eq:KKT_1_2`, and `eq:KKT_final`.
This verifies the equivalence of the full reformulated KKT system and the
reduced KKT system, including an explicit choice of the binary multipliers.
-/

noncomputable section
open Set
open scoped BigOperators
set_option linter.unusedSectionVars false
namespace ContinuousReformulation.Problem

variable {C B I J : Type*} [Fintype C] [Fintype B] [Fintype I] [Fintype J]
variable (P : Problem C B I J)

def binaryMultipliers (_P : Problem C B I J) (x : Space C B)
    (q : Space C B →L[ℝ] ℝ) (b : B) : ℝ := by
  classical
  exact q (0, Pi.single b 1) / (1 - 2 * x.2 b)

/-- Any functional vanishing on continuous directions is a combination of
the binary-equation differentials. -/
theorem functional_binary_decomposition {x : Space C B} (hx : x ∈ P.feasible)
    (q : Space C B →L[ℝ] ℝ)
    (hq : q.comp (ContinuousLinearMap.inl ℝ (C → ℝ) (B → ℝ)) = 0) :
    q = ∑ b, P.binaryMultipliers x q b • P.binaryRow x b := by
  classical
  apply ContinuousLinearMap.ext
  intro d
  have hc : q (d.1, 0) = 0 := congrArg (fun L : (C → ℝ) →L[ℝ] ℝ => L d.1) hq
  have hb : d.2 = ∑ b, d.2 b • Pi.single b (1 : ℝ) := by
    funext b
    simp [Pi.single_apply]
  have hqb : q (0, d.2) = ∑ b, d.2 b * q (0, Pi.single b 1) := by
    have he := congrArg
      (fun z : B → ℝ => (q.comp (ContinuousLinearMap.inr ℝ (C → ℝ) (B → ℝ))) z) hb
    simpa using he
  calc
    q d = q (d.1, 0) + q (0, d.2) := by
      simpa using q.map_add (d.1, 0) (0, d.2)
    _ = ∑ b, d.2 b * q (0, Pi.single b 1) := by rw [hc, zero_add, hqb]
    _ = (∑ b, P.binaryMultipliers x q b • P.binaryRow x b) d := by
      simp only [sum_apply, smul_apply, smul_eq_mul, binaryRow_apply]
      apply Finset.sum_congr rfl
      intro b _
      dsimp [binaryMultipliers]
      field_simp [binary_slope_ne_zero (hx.2.2 b)]

def ReformulatedKKT (x : Space C B) (lam : I → ℝ) (μ : J → ℝ) (ρ : B → ℝ) : Prop :=
  x ∈ P.reformulatedFeasible ∧ (∀ i, 0 ≤ lam i) ∧
    (∑ i, lam i * P.inequality i x) = 0 ∧
    P.df x = (∑ i, lam i • P.dg x i) + (∑ j, μ j • P.dh x j) +
      ∑ b, ρ b • P.binaryRow x b

/-- The binary multiplier can always be chosen as residual divided by `1 - 2 x_b`. -/
theorem kkt_iff_exists_reformulatedKKT {x : Space C B} (lam : I → ℝ) (μ : J → ℝ) :
    P.KKT x lam μ ↔ ∃ ρ : B → ℝ, P.ReformulatedKKT x lam μ ρ := by
  classical
  constructor
  · rintro ⟨hx, hdual, hcomp, hstat⟩
    let q := P.df x - (∑ i, lam i • P.dg x i) - ∑ j, μ j • P.dh x j
    have hq : q.comp (ContinuousLinearMap.inl ℝ (C → ℝ) (B → ℝ)) = 0 := by
      apply ContinuousLinearMap.ext
      intro d
      have he := congrArg (fun L : (C → ℝ) →L[ℝ] ℝ => L d) hstat
      simp [cdf, cdg, cdh, continuousEqualityRows] at he
      change q (d, 0) = 0
      simp only [q, sub_apply, sum_apply, smul_apply, smul_eq_mul]
      linarith
    have hdecomp := P.functional_binary_decomposition hx q hq
    refine ⟨P.binaryMultipliers x q,
      P.feasible_eq_reformulated ▸ hx, hdual, hcomp, ?_⟩
    rw [← hdecomp]
    dsimp [q]
    abel
  · rintro ⟨ρ, hx, hdual, hcomp, hstat⟩
    refine ⟨P.feasible_eq_reformulated.symm ▸ hx, hdual, hcomp, ?_⟩
    apply ContinuousLinearMap.ext
    intro d
    have he := congrArg (fun L : Space C B →L[ℝ] ℝ => L (d, 0)) hstat
    simpa [cdf, cdg, cdh, continuousEqualityRows] using he

end ContinuousReformulation.Problem
