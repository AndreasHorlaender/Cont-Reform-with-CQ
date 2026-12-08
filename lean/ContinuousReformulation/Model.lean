import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic

/-!
# The mixed-binary problem and its continuous reformulation

Source: `problem_statement.tex` of the paper's LaTeX sources, including Definition `definition:C-CQ`.
The coordinate partition is represented by a product of two finite real spaces.
Differentials are continuous linear functionals; this avoids a choice of inner product.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Set Filter
open scoped Topology BigOperators

namespace ContinuousReformulation

abbrev Space (C B : Type*) := (C → ℝ) × (B → ℝ)

def Binary {B : Type*} (b : B → ℝ) : Prop := ∀ i, b i = 0 ∨ b i = 1

theorem binary_equation_iff (t : ℝ) : t * (1 - t) = 0 ↔ t = 0 ∨ t = 1 := by
  rw [mul_eq_zero, sub_eq_zero]
  tauto

theorem binary_slope_ne_zero {t : ℝ} (ht : t = 0 ∨ t = 1) : 1 - 2 * t ≠ 0 := by
  rcases ht with rfl | rfl <;> norm_num

structure Problem (C B I J : Type*) where
  objective : Space C B → ℝ
  inequality : I → Space C B → ℝ
  equality : J → Space C B → ℝ

namespace Problem
variable {C B I J : Type*} [Fintype C] [Fintype B] [Fintype I] [Fintype J]
variable (P : Problem C B I J)

def feasible : Set (Space C B) :=
  {x | (∀ i, 0 ≤ P.inequality i x) ∧ (∀ j, P.equality j x = 0) ∧ Binary x.2}

def reformulatedFeasible : Set (Space C B) :=
  {x | (∀ i, 0 ≤ P.inequality i x) ∧ (∀ j, P.equality j x = 0) ∧
    ∀ b, x.2 b * (1 - x.2 b) = 0}

def fiber (b : B → ℝ) : Set (C → ℝ) := {c | (c, b) ∈ P.feasible}

theorem feasible_eq_reformulated : P.feasible = P.reformulatedFeasible := by
  ext x
  simp only [feasible, reformulatedFeasible, mem_ofPred_eq, binary_equation_iff, Binary]

theorem localMin_iff_reformulated (x : Space C B) :
    IsLocalMinOn P.objective P.feasible x ↔
      IsLocalMinOn P.objective P.reformulatedFeasible x := by
  rw [P.feasible_eq_reformulated]

abbrev Active (x : Space C B) := {i : I // P.inequality i x = 0}

def dg (x : Space C B) (i : I) : Space C B →L[ℝ] ℝ :=
  fderiv ℝ (P.inequality i) x

def dh (x : Space C B) (j : J) : Space C B →L[ℝ] ℝ :=
  fderiv ℝ (P.equality j) x

def df (x : Space C B) : Space C B →L[ℝ] ℝ := fderiv ℝ P.objective x

def binaryRow (_P : Problem C B I J) (x : Space C B) (b : B) : Space C B →L[ℝ] ℝ :=
  (1 - 2 * x.2 b) •
    ((ContinuousLinearMap.proj b : (B → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ (C → ℝ) (B → ℝ)))

@[simp] theorem binaryRow_apply (x d : Space C B) (b : B) :
    P.binaryRow x b d = (1 - 2 * x.2 b) * d.2 b := rfl

theorem hasFDerivAt_binary (x : Space C B) (b : B) :
    HasFDerivAt (fun y : Space C B => y.2 b * (1 - y.2 b))
      (P.binaryRow x b) x := by
  have he := ((ContinuousLinearMap.proj b : (B → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.snd ℝ (C → ℝ) (B → ℝ))).hasFDerivAt (x := x)
  have h := he.mul ((hasFDerivAt_const (1 : ℝ) x).sub he)
  have hd : x.2 b • (0 -
      (ContinuousLinearMap.proj b : (B → ℝ) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ (C → ℝ) (B → ℝ))) +
      (1 - x.2 b) • (ContinuousLinearMap.proj b : (B → ℝ) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ (C → ℝ) (B → ℝ)) = P.binaryRow x b := by
    apply ContinuousLinearMap.ext
    intro d
    change x.2 b * (0 - d.2 b) + (1 - x.2 b) * d.2 b =
      (1 - 2 * x.2 b) * d.2 b
    ring
  rw [← hd]
  exact h

def originalRows (x : Space C B) : P.Active x ⊕ J → Space C B →L[ℝ] ℝ :=
  Sum.elim (fun i => P.dg x i.1) (P.dh x)

def continuousRows (x : Space C B) : P.Active x ⊕ J → (C → ℝ) →L[ℝ] ℝ :=
  fun i => (P.originalRows x i).comp (ContinuousLinearMap.inl ℝ (C → ℝ) (B → ℝ))

def reformulatedRows (x : Space C B) : (P.Active x ⊕ J) ⊕ B → Space C B →L[ℝ] ℝ :=
  Sum.elim (P.originalRows x) (P.binaryRow x)

def continuousEqualityRows (x : Space C B) (j : J) : (C → ℝ) →L[ℝ] ℝ :=
  (P.dh x j).comp (ContinuousLinearMap.inl ℝ (C → ℝ) (B → ℝ))

def reformulatedEqualityRows (x : Space C B) : J ⊕ B → Space C B →L[ℝ] ℝ :=
  Sum.elim (P.dh x) (P.binaryRow x)

def CLICQ (x : Space C B) : Prop := LinearIndependent ℝ (P.continuousRows x)
def LICQ (x : Space C B) : Prop := LinearIndependent ℝ (P.reformulatedRows x)

def CMFCQ (x : Space C B) : Prop :=
  LinearIndependent ℝ (P.continuousEqualityRows x) ∧
  ∃ d : C → ℝ, (∀ j, P.dh x j (d, 0) = 0) ∧
    ∀ i : P.Active x, 0 < P.dg x i.1 (d, 0)

def MFCQ (x : Space C B) : Prop :=
  LinearIndependent ℝ (P.reformulatedEqualityRows x) ∧
  ∃ d : Space C B, (∀ j, P.reformulatedEqualityRows x j d = 0) ∧
    ∀ i : P.Active x, 0 < P.dg x i.1 d

def continuousLinearizedCone (x : Space C B) : Set (C → ℝ) :=
  {d | (∀ i : P.Active x, 0 ≤ P.dg x i.1 (d, 0)) ∧ ∀ j, P.dh x j (d, 0) = 0}

def linearizedCone (x : Space C B) : Set (Space C B) :=
  {d | (∀ i : P.Active x, 0 ≤ P.dg x i.1 d) ∧ (∀ j, P.dh x j d = 0) ∧
    ∀ b, P.binaryRow x b d = 0}

def CACQ (x : Space C B) : Prop :=
  posTangentConeAt (P.fiber x.2) x.1 = P.continuousLinearizedCone x

def ACQ (x : Space C B) : Prop :=
  posTangentConeAt P.reformulatedFeasible x = P.linearizedCone x

end Problem
end ContinuousReformulation
