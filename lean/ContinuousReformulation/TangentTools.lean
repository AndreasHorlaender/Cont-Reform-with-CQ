import ContinuousReformulation.ConstraintQualifications

/-! # Positive tangent cones under smooth maps and orthant products -/

noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace ContinuousReformulation
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Positive tangent vectors admit positive rescalings tending to infinity. -/
theorem positive_tangent_sequence {S : Set E} {x d : E} (hx : x ∈ S)
    (hd : d ∈ posTangentConeAt S x) :
    ∃ (c : ℕ → ℝ) (v : ℕ → E), (∀ n, 0 < c n) ∧ Tendsto c atTop atTop ∧
      Tendsto v atTop (𝓝 0) ∧ (∀ᶠ n in atTop, x + v n ∈ S) ∧
      Tendsto (fun n => c n • v n) atTop (𝓝 d) := by
  by_cases hd0 : d = 0
  · subst d
    refine ⟨(fun n => (n : ℝ) + 1), (fun _ => 0), (fun n => by positivity), ?_,
      tendsto_const_nhds, .of_forall (fun n => by simpa using hx), ?_⟩
    · exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    · simp
  obtain ⟨c, v, hv, hmem, hcv⟩ := mem_tangentConeAt_iff_exists_seq.mp hd
  let r := ‖d‖ / 2
  have hr : 0 < r := half_pos (norm_pos_iff.mpr hd0)
  have hlower : ∀ᶠ n in atTop, r < (c n : ℝ) * ‖v n‖ := by
    have he := (tendsto_order.mp hcv.norm).1 r (half_lt_self (norm_pos_iff.mpr hd0))
    filter_upwards [he] with n hn
    simpa [NNReal.smul_def, norm_smul, Real.norm_of_nonneg (c n).coe_nonneg] using hn
  have hc : Tendsto (fun n => (c n : ℝ)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro M
    have hs : ∀ᶠ n in atTop, ‖v n‖ < r / (|M| + 1) :=
      (tendsto_order.mp hv.norm).2 _ (by simpa using div_pos hr (by positivity : 0 < |M| + 1))
    filter_upwards [hlower, hs] with n hn hs
    have hu : ‖v n‖ * (|M| + 1) < r := (lt_div_iff₀ (by positivity)).mp hs
    by_contra hle
    have hm : (c n : ℝ) < M := lt_of_not_ge hle
    nlinarith [norm_nonneg (v n), le_abs_self M]
  refine ⟨(fun n => max (c n : ℝ) 1), v,
    (fun n => lt_of_lt_of_le zero_lt_one (le_max_right _ _)),
    tendsto_atTop_mono (fun n => le_max_left _ _) hc, hv, hmem, ?_⟩
  apply hcv.congr'
  filter_upwards [hc.eventually_ge_atTop 1] with n hn
  simp [max_eq_left hn, NNReal.smul_def]

/-- Differentiable maps send positive tangent vectors to positive tangent vectors. -/
theorem mapsTo_positive_tangent {φ : E → F} {φ' : E →L[ℝ] F} {x : E}
    (hφ : HasFDerivAt φ φ' x) (S : Set E) :
    MapsTo φ' (posTangentConeAt S x) (posTangentConeAt (φ '' S) (φ x)) := by
  intro d hd
  obtain ⟨c, v, hv, hmem, hcv⟩ := mem_tangentConeAt_iff_exists_seq.mp hd
  apply mem_tangentConeAt_iff_exists_seq.mpr
  refine ⟨c, (fun n => φ (x + v n) - φ x), ?_, ?_, ?_⟩
  · have ht : Tendsto (fun n => x + v n) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.add hv
    simpa using (hφ.continuousAt.tendsto.comp ht).sub_const (φ x)
  · filter_upwards [hmem] with n hn
    exact ⟨x + v n, hn, by simp⟩
  · have ht : Tendsto (fun n => (c n : ℝ) • (φ (x + v n) - φ x)) atTop (𝓝 (φ' d)) :=
      hφ.hasFDerivWithinAt.lim hv hmem hcv
    exact ht

/-- Products with a nonnegative orthant preserve arbitrary tangent directions
in the first factor, subject precisely to the active orthant coordinates. -/
theorem mem_tangent_prod_orthant {I : Type*} [Fintype I] {S : Set E}
    {x d : E} {y w : I → ℝ} (hx : x ∈ S) (hy : ∀ i, 0 ≤ y i)
    (hd : d ∈ posTangentConeAt S x) (hw : ∀ i, y i = 0 → 0 ≤ w i) :
    (d, w) ∈ posTangentConeAt (S ×ˢ {u : I → ℝ | ∀ i, 0 ≤ u i}) (x, y) := by
  obtain ⟨c, v, hcpos, hc, hv, hmem, hcv⟩ := positive_tangent_sequence hx hd
  have hinv : Tendsto (fun n => (c n)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hc
  let z : ℕ → I → ℝ := fun n i => max 0 (y i + (c n)⁻¹ * w i)
  let u : ℕ → I → ℝ := fun n => z n - y
  have hraw (i : I) : Tendsto (fun n => y i + (c n)⁻¹ * w i) atTop (𝓝 (y i)) := by
    simpa using tendsto_const_nhds.add (hinv.mul_const (w i))
  have hz : Tendsto z atTop (𝓝 y) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa [z, max_eq_right (hy i)] using
      (tendsto_const_nhds (x := (0 : ℝ))).max (hraw i)
  have hu : Tendsto u atTop (𝓝 0) := by simpa [u] using hz.sub_const y
  have hcu : Tendsto (fun n => c n • u n) atTop (𝓝 w) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hmax : ∀ᶠ n in atTop, z n i = y i + (c n)⁻¹ * w i := by
      by_cases hy0 : y i = 0
      · exact .of_forall fun n => max_eq_right (by
          simpa [hy0] using mul_nonneg (inv_nonneg.mpr (hcpos n).le) (hw i hy0))
      · have hp : 0 < y i := lt_of_le_of_ne (hy i) (Ne.symm hy0)
        exact ((tendsto_order.mp (hraw i)).1 0 hp).mono (fun n hn => max_eq_right hn.le)
    have he : ∀ᶠ n in atTop, (c n • u n) i = w i := by
      filter_upwards [hmax] with n hn
      change c n * (z n i - y i) = w i
      rw [hn]
      field_simp [(hcpos n).ne']
      ring
    exact (tendsto_congr' he).mpr tendsto_const_nhds
  apply mem_tangentConeAt_iff_exists_seq.mpr
  refine ⟨(fun n => (⟨c n, (hcpos n).le⟩ : NNReal)), (fun n => (v n, u n)),
    hv.prodMk_nhds hu, ?_, ?_⟩
  · filter_upwards [hmem] with n hn
    refine ⟨hn, fun i => ?_⟩
    change 0 ≤ y i + (z n i - y i)
    have hzi : 0 ≤ z n i := le_max_left 0 (y i + (c n)⁻¹ * w i)
    linarith
  · exact hcv.prodMk_nhds hcu

/-- Adding free variables takes the product of the tangent cone with the full space. -/
theorem tangent_prod_univ_eq {S : Set E} {x : E} (hx : x ∈ S) (y : F) :
    posTangentConeAt (S ×ˢ (univ : Set F)) (x, y) =
      posTangentConeAt S x ×ˢ (univ : Set F) := by
  ext d
  constructor
  · intro hd
    refine ⟨?_, mem_univ _⟩
    have hs : (ContinuousLinearMap.fst ℝ E F) '' (S ×ˢ (univ : Set F)) ⊆ S := by
      rintro _ ⟨z, hz, rfl⟩
      exact hz.1
    exact posTangentConeAt_mono hs
      (mapsTo_positive_tangent (ContinuousLinearMap.fst ℝ E F).hasFDerivAt _ hd)
  · rintro ⟨hd, _⟩
    obtain ⟨c, v, hcpos, hc, hv, hmem, hcv⟩ := positive_tangent_sequence hx hd
    have hinv : Tendsto (fun n => (c n)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp hc
    have hu : Tendsto (fun n => (c n)⁻¹ • d.2) atTop (𝓝 (0 : F)) := by
      simpa using hinv.smul_const d.2
    have hcu : Tendsto (fun n => c n • ((c n)⁻¹ • d.2)) atTop (𝓝 d.2) := by
      have he (n : ℕ) : c n • ((c n)⁻¹ • d.2) = d.2 := by
        rw [smul_smul, mul_inv_cancel₀ (hcpos n).ne', one_smul]
      simp only [he]
      exact tendsto_const_nhds
    apply mem_tangentConeAt_iff_exists_seq.mpr
    refine ⟨(fun n => (⟨c n, (hcpos n).le⟩ : NNReal)),
      (fun n => (v n, (c n)⁻¹ • d.2)), hv.prodMk_nhds hu, ?_, ?_⟩
    · exact hmem.mono (fun n hn => ⟨hn, mem_univ _⟩)
    · exact hcv.prodMk_nhds hcu

end ContinuousReformulation
