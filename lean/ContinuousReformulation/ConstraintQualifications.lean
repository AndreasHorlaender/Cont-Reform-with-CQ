import ContinuousReformulation.Model
import Mathlib.Analysis.Calculus.TangentCone.Seq

/-! # Preservation of the three constraint qualifications

Theorems `theorem:LICQ`, `theorem:MFCQ`, and `theorem:ACQ` of the paper.
-/

noncomputable section
open Set Filter
open scoped Topology BigOperators
set_option linter.unusedSectionVars false

namespace ContinuousReformulation
namespace Problem
variable {C B I J : Type*} [Fintype C] [Fintype B] [Fintype I] [Fintype J]
variable (P : Problem C B I J)

/-- The block upper triangular Jacobian argument, with arbitrary original rows. -/
theorem block_rows_independent {A : Type*} [Fintype A] (x : Space C B)
    (hx : Binary x.2) (r : A → Space C B →L[ℝ] ℝ)
    (hr : LinearIndependent ℝ
      (fun a => (r a).comp (ContinuousLinearMap.inl ℝ (C → ℝ) (B → ℝ)))) :
    LinearIndependent ℝ (Sum.elim r (P.binaryRow x)) := by
  classical
  rw [Fintype.linearIndependent_iff] at hr ⊢
  intro a ha
  have hleft : ∑ i, a (Sum.inl i) •
      (r i).comp (ContinuousLinearMap.inl ℝ (C → ℝ) (B → ℝ)) = 0 := by
    ext d
    have he := congrArg (fun L : Space C B →L[ℝ] ℝ => L (d, 0)) ha
    simpa [Fintype.sum_sum_type, binaryRow] using he
  have hzero := hr _ hleft
  intro i
  cases i with
  | inl i => exact hzero i
  | inr b =>
    have he := congrArg
      (fun L : Space C B →L[ℝ] ℝ => L (0, Pi.single b 1)) ha
    have hm : a (Sum.inr b) * (1 - 2 * x.2 b) = 0 := by
      simpa [Fintype.sum_sum_type, hzero, binaryRow, Pi.single_apply,
        mul_ite, ite_mul] using he
    exact (mul_eq_zero.mp hm).resolve_right (binary_slope_ne_zero (hx b))

/-- Paper Theorem `theorem:LICQ`. -/
theorem licq_of_clicq {x : Space C B} (hx : x ∈ P.feasible) (hcq : P.CLICQ x) :
    P.LICQ x := by
  classical
  exact P.block_rows_independent x hx.2.2 (P.originalRows x) hcq

/-- Paper Theorem `theorem:MFCQ`. The lifted direction is `(d_C, 0)`. -/
theorem mfcq_of_cmfcq {x : Space C B} (hx : x ∈ P.feasible) (hcq : P.CMFCQ x) :
    P.MFCQ x := by
  rcases hcq with ⟨hr, d, he, hg⟩
  refine ⟨P.block_rows_independent x hx.2.2 (P.dh x) hr, (d, 0), ?_, hg⟩
  intro j
  cases j with
  | inl j => exact he j
  | inr b => simp [reformulatedEqualityRows]

/-- The binary components of every linearized feasible direction vanish. -/
theorem linearized_binary_zero {x d : Space C B} (hx : x ∈ P.feasible)
    (hd : d ∈ P.linearizedCone x) : d.2 = 0 := by
  funext b
  exact (mul_eq_zero.mp (hd.2.2 b)).resolve_left (binary_slope_ne_zero (hx.2.2 b))

/-- The linearized-cone product identity used in the proof of ACQ. -/
theorem linearizedCone_eq {x : Space C B} (hx : x ∈ P.feasible) :
    P.linearizedCone x = P.continuousLinearizedCone x ×ˢ ({0} : Set (B → ℝ)) := by
  ext d
  constructor
  · intro hd
    have hz := P.linearized_binary_zero hx hd
    refine ⟨?_, hz⟩
    change (∀ i : P.Active x, 0 ≤ P.dg x i.1 (d.1, 0)) ∧
      ∀ j, P.dh x j (d.1, 0) = 0
    rw [← hz]
    exact ⟨hd.1, hd.2.1⟩
  · rintro ⟨hd, hz⟩
    have he : d = (d.1, 0) := Prod.ext rfl hz
    rw [he]
    exact ⟨hd.1, hd.2, fun b => by simp⟩

/-- Distinct binary scalars are separated by a distance of one. -/
theorem binary_eq_of_close {a b : ℝ} (ha : a = 0 ∨ a = 1)
    (hb : b = 0 ∨ b = 1) (hab : |a - b| < 1) : a = b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num at *

/-- The feasible set is locally a single continuous fiber. The tangent cone
therefore has exactly zero binary components, without any CQ assumption. -/
theorem tangentCone_eq {x : Space C B} (hx : x ∈ P.feasible) :
    posTangentConeAt P.feasible x =
      posTangentConeAt (P.fiber x.2) x.1 ×ˢ ({0} : Set (B → ℝ)) := by
  ext d
  constructor
  · intro hd
    obtain ⟨c, v, hv, hmem, hcv⟩ := mem_tangentConeAt_iff_exists_seq.mp hd
    have hsmall : ∀ᶠ n in atTop, ‖v n‖ < 1 :=
      (tendsto_order.mp hv.norm).2 1 (by simp)
    have hzero : ∀ᶠ n in atTop, (v n).2 = 0 := by
      filter_upwards [hmem, hsmall] with n hn hs
      funext b
      have hb : (x + v n).2 b = x.2 b := binary_eq_of_close (hn.2.2 b) (hx.2.2 b) (by
        have hbound : ‖(v n).2 b‖ < 1 :=
          (norm_le_pi_norm (v n).2 b).trans_lt ((norm_snd_le (v n)).trans_lt hs)
        simpa [Real.norm_eq_abs, sub_eq_add_neg, add_assoc] using hbound)
      have hb' : x.2 b + (v n).2 b = x.2 b + 0 := by simpa using hb
      exact add_left_cancel hb'
    have hzlim : Tendsto (fun n => (c n) • (v n).2) atTop (𝓝 (0 : B → ℝ)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [hzero] with n hn
      simp [hn]
    have hright : Tendsto (fun n => (c n • v n).2) atTop (𝓝 d.2) :=
      (continuous_snd.tendsto d).comp hcv
    have hdz : d.2 = 0 := tendsto_nhds_unique hright hzlim
    refine ⟨?_, hdz⟩
    apply mem_tangentConeAt_iff_exists_seq.mpr
    refine ⟨c, (fun n => (v n).1), (continuous_fst.tendsto (0 : Space C B)).comp hv, ?_, ?_⟩
    · filter_upwards [hmem, hzero] with n hn hz
      change (x.1 + (v n).1, x.2 + (v n).2) ∈ P.feasible at hn
      change (x.1 + (v n).1, x.2) ∈ P.feasible
      simpa only [hz, add_zero] using hn
    · exact (continuous_fst.tendsto d).comp hcv
  · rintro ⟨hd, hz⟩
    obtain ⟨c, v, hv, hmem, hcv⟩ := mem_tangentConeAt_iff_exists_seq.mp hd
    have he : d = (d.1, 0) := Prod.ext rfl hz
    rw [he]
    apply mem_tangentConeAt_iff_exists_seq.mpr
    refine ⟨c, (fun n => (v n, (0 : B → ℝ))), ?_, ?_, ?_⟩
    · exact hv.prodMk_nhds tendsto_const_nhds
    · filter_upwards [hmem] with n hn
      change (x.1 + v n, x.2 + 0) ∈ P.feasible
      simpa [fiber] using hn
    · simpa using hcv.prodMk_nhds (tendsto_const_nhds (x := (0 : B → ℝ)))

/-- Paper Theorem `theorem:ACQ`. In fact both tangent and linearized
cones split as products with `{0}`, so the two ACQs are equivalent. -/
theorem acq_iff_cacq {x : Space C B} (hx : x ∈ P.feasible) :
    P.ACQ x ↔ P.CACQ x := by
  rw [ACQ, ← P.feasible_eq_reformulated, P.tangentCone_eq hx, P.linearizedCone_eq hx]
  constructor
  · intro he
    ext d
    have hh := congrArg (fun s : Set (Space C B) => (d, 0) ∈ s) he
    simpa only [mem_prod, mem_singleton_iff, and_true] using Iff.of_eq hh
  · intro he
    rw [CACQ] at he
    rw [he]

theorem acq_of_cacq {x : Space C B} (hx : x ∈ P.feasible) (hcq : P.CACQ x) :
    P.ACQ x := (P.acq_iff_cacq hx).mpr hcq

end Problem
end ContinuousReformulation
