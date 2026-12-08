import ContinuousReformulation.ClosedCone
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The finite-dimensional Farkas lemma for continuous linear functionals

This supplies the classical linear-algebra ingredient in the paper's KKT theorem.
Closedness of the finitely generated cone is proved in `ClosedCone.lean`.
-/

noncomputable section
open Set
open scoped BigOperators
namespace ContinuousReformulation

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype A]

/-- A nonnegative functional on the intersection of finitely many homogeneous
half-spaces is a nonnegative linear combination of their defining functionals. -/
theorem farkas (r : A → StrongDual ℝ E) (f : StrongDual ℝ E)
    (hf : ∀ d, (∀ i, 0 ≤ r i d) → 0 ≤ f d) :
    ∃ a : A → ℝ, (∀ i, 0 ≤ a i) ∧ f = ∑ i, a i • r i := by
  classical
  let S := FiniteCone.cone Finset.univ r
  have hzero : (0 : StrongDual ℝ E) ∈ S := by
    exact ⟨0, fun _ => le_rfl, by simp⟩
  let K₀ : PointedCone ℝ (StrongDual ℝ E) := PointedCone.ofConeComb S ⟨0, hzero⟩ (by
    rintro u ⟨a, ha, rfl⟩ v ⟨b, hb, rfl⟩ s hs t ht
    refine ⟨(fun i => s * a i + t * b i),
      (fun i => add_nonneg (mul_nonneg hs (ha i)) (mul_nonneg ht (hb i))), ?_⟩
    simp [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum])
  let K : ProperCone ℝ (StrongDual ℝ E) :=
    { K₀ with isClosed' := FiniteCone.closed_conic Finset.univ r }
  have hmem : f ∈ K := by
    by_contra hn
    obtain ⟨L, hL, hLf⟩ := K.hyperplane_separation_point hn
    let L' : Module.Dual ℝ (Module.Dual ℝ E) :=
      L.toLinearMap.comp
        (LinearMap.toContinuousLinearMap : Module.Dual ℝ E ≃ₗ[ℝ] StrongDual ℝ E).toLinearMap
    let d := (Module.evalEquiv ℝ E).symm L'
    have hd (q : StrongDual ℝ E) : L q = q d := by
      exact (Module.apply_evalEquiv_symm_apply ℝ E q.toLinearMap L').symm
    have hr : ∀ i, 0 ≤ r i d := by
      intro i
      rw [← hd]
      apply hL
      show r i ∈ S
      refine ⟨Pi.single i 1, ?_, ?_⟩
      · intro j
        simp only [Pi.single_apply]
        split_ifs <;> norm_num
      · simp [Pi.single_apply, ite_smul]
    have hfd := hf d hr
    rw [← hd] at hfd
    exact (not_lt_of_ge hfd) hLf
  obtain ⟨a, ha, he⟩ := hmem
  exact ⟨a, ha, he.symm⟩

end ContinuousReformulation
