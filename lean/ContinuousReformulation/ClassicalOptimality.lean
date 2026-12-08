import ContinuousReformulation.Farkas
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Classical smooth optimality ingredients

These are proved here rather than postulated as additional assumptions on the paper.
-/

noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace ContinuousReformulation

variable {E A J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype A] [Fintype J]

/-- Full row rank is equivalent to surjectivity of the row evaluation map. -/
theorem rows_surjective (r : J → StrongDual ℝ E) (hr : LinearIndependent ℝ r) :
    Function.Surjective (ContinuousLinearMap.pi r) := by
  classical
  let R := (ContinuousLinearMap.pi r).toLinearMap
  change Function.Surjective R
  apply LinearMap.dualMap_injective_iff.mp
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro L hL
  obtain ⟨a, rfl⟩ := (LinearEquiv.piRing ℝ ℝ J ℝ).symm.surjective L
  have ha : ∑ j, a j • r j = 0 := by
    apply ContinuousLinearMap.ext
    intro d
    have he := congrArg (fun q : Module.Dual ℝ E => q d) hL
    simpa [R, LinearEquiv.piRing_symm_apply, mul_comm] using he
  have hz : a = 0 := funext (Fintype.linearIndependent_iff.mp hr a ha)
  simp [hz]

/-- The multiplier form of Farkas, with unrestricted equality multipliers. -/
theorem multipliers_of_nonneg [FiniteDimensional ℝ E]
    (g : A → StrongDual ℝ E) (h : J → StrongDual ℝ E) (f : StrongDual ℝ E)
    (hf : ∀ d, (∀ i, 0 ≤ g i d) → (∀ j, h j d = 0) → 0 ≤ f d) :
    ∃ (a : A → ℝ) (b : J → ℝ), (∀ i, 0 ≤ a i) ∧
      f = (∑ i, a i • g i) + ∑ j, b j • h j := by
  let r : A ⊕ (J ⊕ J) → StrongDual ℝ E :=
    Sum.elim g (Sum.elim h (fun j => -h j))
  obtain ⟨c, hc, he⟩ := farkas r f (by
    intro d hd
    apply hf d (fun i => hd (Sum.inl i))
    intro j
    have hp := hd (Sum.inr (Sum.inl j))
    have hn := hd (Sum.inr (Sum.inr j))
    change 0 ≤ h j d at hp
    change 0 ≤ -h j d at hn
    linarith)
  refine ⟨(fun i => c (Sum.inl i)),
    (fun j => c (Sum.inr (Sum.inl j)) - c (Sum.inr (Sum.inr j))),
    (fun i => hc (Sum.inl i)), ?_⟩
  rw [he]
  simp only [Fintype.sum_sum_type, r, Sum.elim_inl, Sum.elim_inr]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  module

/-- A submersion admits a differentiable feasible curve in every kernel direction. -/
theorem equality_curve [CompleteSpace E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H : E → F} {H' : E →L[ℝ] F} {x d : E}
    (hH : HasStrictFDerivAt H H' x) (hR : H'.range = ⊤) (hd : H' d = 0) :
    ∃ γ : ℝ → E, γ 0 = x ∧ HasDerivAt γ d 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), H (γ t) = H x := by
  let v : H'.ker := ⟨d, hd⟩
  let γ : ℝ → E := fun t => hH.implicitFunction H H' hR (H x) (t • v)
  have hk : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hγ : HasDerivAt γ d 0 := by
    have he := (hH.to_implicitFunction hR).hasFDerivAt.comp_hasDerivAt_of_eq 0 hk (by simp)
    simpa [γ, Function.comp_def, v] using he
  refine ⟨γ, by simp [γ], hγ, ?_⟩
  have ht : Tendsto (fun t : ℝ => (H x, t • v)) (𝓝 0) (𝓝 (H x, 0)) := by
    simpa using tendsto_const_nhds.prodMk_nhds hk.continuousAt
  exact ht.eventually (hH.map_implicitFunction_eq hR)

/-- A positive derivative at a zero of a scalar function gives positivity just to the right. -/
theorem eventually_pos_of_deriv_pos {φ : ℝ → ℝ} {a : ℝ}
    (hφ : HasDerivAt φ a 0) (h0 : φ 0 = 0) (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < φ t := by
  have hp := (tendsto_order.mp hφ.tendsto_slope_zero_right).1 0 ha
  filter_upwards [hp, self_mem_nhdsWithin] with t ht ht0
  have ht' : 0 < t := ht0
  simpa only [zero_add, h0, sub_zero, smul_eq_mul] using
    (pos_of_mul_pos_right ht (inv_nonneg.mpr ht'.le))

/-- A local minimum has no decreasing direction that is tangent to the equality
manifold and strictly enters all active inequalities. -/
theorem nonneg_of_strict_direction [CompleteSpace E]
    {f : E → ℝ} {g : A → E → ℝ} {h : J → E → ℝ}
    {f' : StrongDual ℝ E} {g' : A → StrongDual ℝ E} {h' : J → StrongDual ℝ E}
    {x d : E}
    (hf : HasFDerivAt f f' x) (hg : ∀ i, HasFDerivAt (g i) (g' i) x)
    (hh : ∀ j, HasStrictFDerivAt (h j) (h' j) x)
    (hx : (∀ i, 0 ≤ g i x) ∧ (∀ j, h j x = 0))
    (hm : IsLocalMinOn f {y | (∀ i, 0 ≤ g i y) ∧ ∀ j, h j y = 0} x)
    (hlin : LinearIndependent ℝ h')
    (hgd : ∀ i, g i x = 0 → 0 < g' i d) (hhd : ∀ j, h' j d = 0) :
    0 ≤ f' d := by
  let H : E → J → ℝ := fun y j => h j y
  let H' : E →L[ℝ] (J → ℝ) := ContinuousLinearMap.pi h'
  have hH : HasStrictFDerivAt H H' x := hasStrictFDerivAt_pi.mpr hh
  have hR : H'.range = ⊤ := LinearMap.range_eq_top.mpr (rows_surjective h' hlin)
  have hd : H' d = 0 := funext hhd
  obtain ⟨γ, hγ0, hγ, heq⟩ := equality_curve hH hR hd
  have hgi (i : A) : HasDerivAt (fun t => g i (γ t)) (g' i d) 0 := by
    simpa [Function.comp_def] using (hg i).comp_hasDerivAt_of_eq 0 hγ hγ0.symm
  have hpos (i : A) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ g i (γ t) := by
    by_cases hi : g i x = 0
    · exact (eventually_pos_of_deriv_pos (hgi i) (by rw [hγ0, hi]) (hgd i hi)).mono
        (fun _ ht => ht.le)
    · have hp : 0 < g i x := lt_of_le_of_ne (hx.1 i) (Ne.symm hi)
      have ht : Tendsto (fun t => g i (γ t)) (𝓝[>] 0) (𝓝 (g i x)) := by
        simpa [hγ0] using (hgi i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact ((tendsto_order.mp ht).1 0 hp).mono (fun _ ht => ht.le)
  have hfeas : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (∀ i, 0 ≤ g i (γ t)) ∧ ∀ j, h j (γ t) = 0 := by
    filter_upwards [eventually_all.mpr hpos, heq.filter_mono nhdsWithin_le_nhds] with t hp he
    refine ⟨hp, fun j => ?_⟩
    exact (congrFun he j).trans (hx.2 j)
  have hlim : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    simpa [hγ0] using hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ht : Tendsto γ (𝓝[>] (0 : ℝ))
      (𝓝[{y | (∀ i, 0 ≤ g i y) ∧ ∀ j, h j y = 0}] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, hfeas⟩
  have hfc : HasDerivAt (fun t => f (γ t)) (f' d) 0 := by
    simpa [Function.comp_def] using hf.comp_hasDerivAt_of_eq 0 hγ hγ0.symm
  apply ge_of_tendsto hfc.tendsto_slope_zero_right
  filter_upwards [ht.eventually hm, self_mem_nhdsWithin] with t hmin ht0
  simp only [zero_add, hγ0, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt ht0)) (sub_nonneg.mpr hmin)

/-- The first-order geometric condition under MFCQ. A strictly feasible
linearized direction is added with a coefficient tending to zero. -/
theorem nonneg_of_mfcq [CompleteSpace E]
    {f : E → ℝ} {g : A → E → ℝ} {h : J → E → ℝ}
    {f' : StrongDual ℝ E} {g' : A → StrongDual ℝ E} {h' : J → StrongDual ℝ E}
    {x : E}
    (hf : HasFDerivAt f f' x) (hg : ∀ i, HasFDerivAt (g i) (g' i) x)
    (hh : ∀ j, HasStrictFDerivAt (h j) (h' j) x)
    (hx : (∀ i, 0 ≤ g i x) ∧ (∀ j, h j x = 0))
    (hm : IsLocalMinOn f {y | (∀ i, 0 ≤ g i y) ∧ ∀ j, h j y = 0} x)
    (hlin : LinearIndependent ℝ h')
    (hv : ∃ v, (∀ j, h' j v = 0) ∧ ∀ i, g i x = 0 → 0 < g' i v) :
    ∀ d, (∀ i, g i x = 0 → 0 ≤ g' i d) → (∀ j, h' j d = 0) → 0 ≤ f' d := by
  obtain ⟨v, hhv, hgv⟩ := hv
  intro d hgd hhd
  have hε (ε : ℝ) (hε : 0 < ε) : 0 ≤ f' (d + ε • v) := by
    apply nonneg_of_strict_direction hf hg hh hx hm hlin
    · intro i hi
      simp only [map_add, map_smul, smul_eq_mul]
      exact add_pos_of_nonneg_of_pos (hgd i hi) (mul_pos hε (hgv i hi))
    · intro j
      simp [hhd j, hhv j]
  have hcont : Continuous (fun ε : ℝ => f' (d + ε • v)) := by fun_prop
  have ht : Tendsto (fun ε : ℝ => f' (d + ε • v)) (𝓝[>] 0) (𝓝 (f' d)) := by
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε0
  exact hε ε hε0

end ContinuousReformulation
