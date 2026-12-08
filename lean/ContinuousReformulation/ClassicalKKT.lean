import ContinuousReformulation.ClassicalOptimality
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # The classical KKT theorem for smooth nonlinear programs

The proof of `theorem:KKT` in the paper applies "the classic KKT theorems
under ACQ, MFCQ, or LICQ" to the continuous reformulation `prob:MBNLP_ref`.
This file states and proves that classical theorem for an arbitrary smooth
nonlinear program on a finite-dimensional real normed space, with the sign
convention `g ≥ 0`, `h = 0` of the paper.
-/

noncomputable section
open Set Filter
open scoped Topology BigOperators
set_option linter.unusedSectionVars false

namespace ContinuousReformulation

/-- A nonlinear program `min f(x)` s.t. `g_i(x) ≥ 0`, `h_j(x) = 0`. -/
structure NLP (E I J : Type*) where
  objective : E → ℝ
  inequality : I → E → ℝ
  equality : J → E → ℝ

namespace NLP
variable {E I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [Fintype J]
variable (N : NLP E I J)

def feasible : Set E := {x | (∀ i, 0 ≤ N.inequality i x) ∧ ∀ j, N.equality j x = 0}

abbrev Active (x : E) := {i : I // N.inequality i x = 0}

def df (x : E) : StrongDual ℝ E := fderiv ℝ N.objective x
def dg (x : E) (i : I) : StrongDual ℝ E := fderiv ℝ (N.inequality i) x
def dh (x : E) (j : J) : StrongDual ℝ E := fderiv ℝ (N.equality j) x

/-- Gradients of the active inequalities and of all equalities. -/
def activeRows (x : E) : N.Active x ⊕ J → StrongDual ℝ E :=
  Sum.elim (fun i => N.dg x i.1) (N.dh x)

def LICQ (x : E) : Prop := LinearIndependent ℝ (N.activeRows x)

def MFCQ (x : E) : Prop :=
  LinearIndependent ℝ (N.dh x) ∧
    ∃ d : E, (∀ j, N.dh x j d = 0) ∧ ∀ i : N.Active x, 0 < N.dg x i.1 d

def linearizedCone (x : E) : Set E :=
  {d | (∀ i : N.Active x, 0 ≤ N.dg x i.1 d) ∧ ∀ j, N.dh x j d = 0}

/-- Abadie's CQ, with the (Bouligand) tangent cone of mathlib. -/
def ACQ (x : E) : Prop := posTangentConeAt N.feasible x = N.linearizedCone x

def KKT (x : E) (lam : I → ℝ) (μ : J → ℝ) : Prop :=
  x ∈ N.feasible ∧ (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i * N.inequality i x) = 0 ∧
    N.df x = (∑ i, lam i • N.dg x i) + ∑ j, μ j • N.dh x j

/-- LICQ implies MFCQ. -/
theorem mfcq_of_licq {x : E} (hcq : N.LICQ x) : N.MFCQ x := by
  classical
  obtain ⟨d, hd⟩ := rows_surjective (N.activeRows x) hcq
    (Sum.elim (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)))
  refine ⟨hcq.comp Sum.inr Sum.inr_injective, d, ?_, ?_⟩
  · intro j
    exact congrFun hd (Sum.inr j)
  · intro i
    have he : N.dg x i.1 d = 1 := congrFun hd (Sum.inl i)
    rw [he]
    norm_num

/-- Under ACQ, a local minimizer has no linearized descent direction. -/
theorem firstOrder_of_acq {x : E} (hm : IsLocalMinOn N.objective N.feasible x)
    (hf : HasFDerivAt N.objective (N.df x) x) (hcq : N.ACQ x) :
    ∀ d ∈ N.linearizedCone x, 0 ≤ N.df x d := by
  intro d hd
  exact hm.hasFDerivWithinAt_nonneg hf.hasFDerivWithinAt (hcq.symm ▸ hd)

/-- Under MFCQ, a local minimizer has no linearized descent direction. -/
theorem firstOrder_of_mfcq [CompleteSpace E] {x : E} (hx : x ∈ N.feasible)
    (hm : IsLocalMinOn N.objective N.feasible x)
    (hf : HasFDerivAt N.objective (N.df x) x)
    (hg : ∀ i, HasFDerivAt (N.inequality i) (N.dg x i) x)
    (hh : ∀ j, HasStrictFDerivAt (N.equality j) (N.dh x j) x)
    (hcq : N.MFCQ x) :
    ∀ d ∈ N.linearizedCone x, 0 ≤ N.df x d := by
  have hn := nonneg_of_mfcq hf hg hh hx hm hcq.1 (by
    obtain ⟨v, hhv, hgv⟩ := hcq.2
    exact ⟨v, hhv, fun i hi => hgv ⟨i, hi⟩⟩)
  intro d hd
  exact hn d (fun i hi => hd.1 ⟨i, hi⟩) hd.2

/-- Farkas: the geometric first-order condition yields KKT multipliers;
inactive inequality multipliers are extended by zero. -/
theorem kkt_of_nonneg [FiniteDimensional ℝ E] {x : E} (hx : x ∈ N.feasible)
    (hn : ∀ d ∈ N.linearizedCone x, 0 ≤ N.df x d) :
    ∃ (lam : I → ℝ) (μ : J → ℝ), N.KKT x lam μ := by
  classical
  obtain ⟨a, μ, ha, he⟩ := multipliers_of_nonneg
    (fun i : N.Active x => N.dg x i.1) (N.dh x) (N.df x)
    (fun d hg hh => hn d ⟨hg, hh⟩)
  let lam : I → ℝ := fun i => if hi : N.inequality i x = 0 then a ⟨i, hi⟩ else 0
  have hsum : (∑ i : N.Active x, a i • N.dg x i.1) = ∑ i, lam i • N.dg x i := by
    apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
    · intro i hi
      have hni : N.inequality i x ≠ 0 := by
        intro hz
        exact hi ⟨⟨i, hz⟩, rfl⟩
      simp [lam, hni]
    · intro i
      simp [lam, i.property]
  refine ⟨lam, μ, hx, ?_, ?_, ?_⟩
  · intro i
    dsimp [lam]
    split_ifs with hi
    · exact ha ⟨i, hi⟩
    · exact le_rfl
  · apply Finset.sum_eq_zero
    intro i _
    by_cases hi : N.inequality i x = 0 <;> simp [lam, hi]
  · rw [← hsum]
    exact he

/-- **Classical KKT theorem.** A local minimizer of a continuously differentiable
nonlinear program at which ACQ, MFCQ, or LICQ holds is a KKT point. -/
theorem kkt [FiniteDimensional ℝ E] {x : E} (hx : x ∈ N.feasible)
    (hm : IsLocalMinOn N.objective N.feasible x)
    (hf : ContDiff ℝ 1 N.objective)
    (hg : ∀ i, ContDiff ℝ 1 (N.inequality i))
    (hh : ∀ j, ContDiff ℝ 1 (N.equality j))
    (hcq : N.ACQ x ∨ N.MFCQ x ∨ N.LICQ x) :
    ∃ (lam : I → ℝ) (μ : J → ℝ), N.KKT x lam μ := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hdf : HasFDerivAt N.objective (N.df x) x :=
    (hf.hasStrictFDerivAt (by norm_num)).hasFDerivAt
  have hdg : ∀ i, HasFDerivAt (N.inequality i) (N.dg x i) x :=
    fun i => ((hg i).hasStrictFDerivAt (by norm_num)).hasFDerivAt
  have hdh : ∀ j, HasStrictFDerivAt (N.equality j) (N.dh x j) x :=
    fun j => (hh j).hasStrictFDerivAt (by norm_num)
  apply N.kkt_of_nonneg hx
  rcases hcq with hcq | hcq | hcq
  · exact N.firstOrder_of_acq hm hdf hcq
  · exact N.firstOrder_of_mfcq hx hm hdf hdg hdh hcq
  · exact N.firstOrder_of_mfcq hx hm hdf hdg hdh (N.mfcq_of_licq hcq)

end NLP
end ContinuousReformulation
