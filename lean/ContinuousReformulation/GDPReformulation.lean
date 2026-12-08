import ContinuousReformulation.GDP
import ContinuousReformulation.TangentTools
import ContinuousReformulation.KKT

/-! # The continuous reformulation `prob:GDP_ref` of a GDP and its CQs

Source: `remark:GDP` in `gdp.tex` of the paper's LaTeX sources. Problem `prob:GDP_ref` is formalized
literally as an instance of `Problem` (i.e. of `prob:MBNLP`, whose reformulation
`prob:MBNLP_ref` it is): its continuous variables are `(x_C, ξ, η)`, its binary
variables are `x_B`, its inequalities are `prob:GDP_ref_local_g` together with the
two selector bounds `prob:GDP_ref_alpha_beta`, and its equalities are
`prob:GDP_ref_local_h`. The slacks enter with the variable coefficients
`1 - x_i`. The disjunct constraints may depend on all original variables, and
the constraint index types may differ between disjuncts.

Main results, for a feasible point with selected disjunct `i*`:
* `ref_feasible_iff`: `x` is feasible for `prob:GDP` iff it lifts to a feasible
  point of `prob:GDP_ref`;
* `cclicq`, `ccmfcq`, `ccacq`: C-LICQ, C-MFCQ, or C-ACQ of the selected disjunct
  (the MBNLP with constraints `g^{i*} ≥ 0`, `h^{i*} = 0`) imply C-LICQ, C-MFCQ,
  or C-ACQ of `prob:GDP_ref`;
* `licq`, `mfcq`, `acq`: hence LICQ, MFCQ, or ACQ holds for `prob:GDP_ref`
  (Theorems `theorem:LICQ`--`theorem:ACQ`).
-/

noncomputable section
open Set Filter
open scoped Topology BigOperators
set_option linter.unusedSectionVars false

namespace ContinuousReformulation

/-- Rows are linearly independent if every right-hand side is attained. -/
theorem linearIndependent_of_forall_exists {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (R : ι → StrongDual ℝ E)
    (h : ∀ t : ι → ℝ, ∃ d, ∀ r, R r d = t r) : LinearIndependent ℝ R := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  obtain ⟨d, hd⟩ := h a
  have h0 : ∑ r, a r * a r = 0 := by
    have he := congrArg (fun φ : StrongDual ℝ E => φ d) ha
    simpa [sum_apply, smul_apply, hd] using he
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => mul_self_nonneg (a r))).mp h0
  intro r
  exact mul_self_eq_zero.mp (hz r (Finset.mem_univ r))

/-- The tangent cone of a continuous fiber lies in its linearized cone whenever
the active constraints are differentiable. -/
theorem Problem.fiber_tangent_subset {C B I J : Type*} [Fintype C] [Fintype B]
    [Fintype I] [Fintype J] (P : Problem C B I J) {x : Space C B} (hx : x ∈ P.feasible)
    (hg : ∀ i : P.Active x, DifferentiableAt ℝ (P.inequality i.1) x)
    (hh : ∀ j, DifferentiableAt ℝ (P.equality j) x) :
    posTangentConeAt (P.fiber x.2) x.1 ⊆ P.continuousLinearizedCone x := by
  intro d hd
  have hfix := (Problem.hasStrictFDerivAt_fix_binary x).hasFDerivAt
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have hφ := (hg i).hasFDerivAt.comp x.1 hfix
    have hm : IsLocalMinOn (fun c => P.inequality i.1 (c, x.2)) (P.fiber x.2) x.1 := by
      filter_upwards [self_mem_nhdsWithin] with c hc
      change P.inequality i.1 x ≤ P.inequality i.1 (c, x.2)
      rw [i.2]
      exact hc.1 i.1
    exact hm.hasFDerivWithinAt_nonneg hφ.hasFDerivWithinAt hd
  · have hφ := (hh j).hasFDerivAt.comp x.1 hfix
    have hm : IsLocalMinOn (fun c => P.equality j (c, x.2)) (P.fiber x.2) x.1 := by
      filter_upwards [self_mem_nhdsWithin] with c hc
      change P.equality j x ≤ P.equality j (c, x.2)
      rw [hc.2.1 j, hx.2.1 j]
    have hM : IsLocalMaxOn (fun c => P.equality j (c, x.2)) (P.fiber x.2) x.1 := by
      filter_upwards [self_mem_nhdsWithin] with c hc
      change P.equality j (c, x.2) ≤ P.equality j x
      rw [hc.2.1 j, hx.2.1 j]
    exact le_antisymm (hM.hasFDerivWithinAt_nonpos hφ.hasFDerivWithinAt hd)
      (hm.hasFDerivWithinAt_nonneg hφ.hasFDerivWithinAt hd)

namespace GDPRef

/-- The continuous variables `(x_C, ξ, η)` of `prob:GDP_ref`. -/
abbrev Cont (C : Type*) {D : Type*} (M L : D → Type*) := C ⊕ ((Σ i, M i) ⊕ (Σ i, L i))

/-- The data of `prob:GDP` after moving the global constraints into the disjuncts.
`sel i` is the binary variable `x_i` of disjunct `i ∈ D ⊆ B`. -/
structure Data (C B D : Type*) (M L : D → Type*) where
  objective : Space C B → ℝ
  sel : D → B
  g : (i : D) → M i → Space C B → ℝ
  h : (i : D) → L i → Space C B → ℝ
  α : ℝ
  β : ℝ

namespace Data
variable {C B D : Type*} [Fintype C] [Fintype B] [Fintype D]
  {M L : D → Type*} [∀ i, Fintype (M i)] [∀ i, Fintype (L i)]
variable (G : Data C B D M L)

/-- The original variables `x = (x_C, x_B)` of a point of `prob:GDP_ref`. -/
def orig (z : Space (Cont C M L) B) : Space C B := (fun c => z.1 (Sum.inl c), z.2)

/-- Problem `prob:GDP_ref`. -/
def ref : Problem (Cont C M L) B ((Σ i, M i) ⊕ Bool) (Σ i, L i) where
  objective z := G.objective (orig z)
  inequality := Sum.elim
    (fun q z => G.g q.1 q.2 (orig z) + (1 - z.2 (G.sel q.1)) * z.1 (Sum.inr (Sum.inl q)))
    (fun s z => if s then G.β - ∑ i, z.2 (G.sel i) else ∑ i, z.2 (G.sel i) - G.α)
  equality q z := G.h q.1 q.2 (orig z) + (1 - z.2 (G.sel q.1)) * z.1 (Sum.inr (Sum.inr q))

/-- The MBNLP of disjunct `i`: constraints `g^i ≥ 0`, `h^i = 0`, binary `x_B`. -/
def selected (i : D) : Problem C B (M i) (L i) where
  objective := G.objective
  inequality := G.g i
  equality := G.h i

/-- A point of `prob:GDP_ref` with given original variables and slacks. -/
def lift (x : Space C B) (ξ : (Σ i, M i) → ℝ) (η : (Σ i, L i) → ℝ) :
    Space (Cont C M L) B :=
  (Sum.elim x.1 (Sum.elim ξ η), x.2)

/-- Projection/lifting: `x` is feasible for `prob:GDP` iff some choice of the
free slacks makes it feasible for `prob:GDP_ref`. -/
theorem ref_feasible_iff (hα : 0 < G.α ∧ G.α < 1) (hβ : 1 < G.β ∧ G.β < 2)
    (x : Space C B) :
    (Binary x.2 ∧ GDP.feasible (fun i => x.2 (G.sel i))
        (fun i k => G.g i k x) (fun i k => G.h i k x)) ↔
      ∃ (ξ : (Σ i, M i) → ℝ) (η : (Σ i, L i) → ℝ), lift x ξ η ∈ G.ref.feasible := by
  constructor
  · rintro ⟨hb, hf⟩
    obtain ⟨ξ, η, h1, h2, h3, h4⟩ :=
      (GDP.feasible_iff_exists_slacks _ _ _ hα hβ).mp hf
    refine ⟨fun q => ξ q.1 q.2, fun q => η q.1 q.2, ?_, ?_, hb⟩
    · rintro (q | s)
      · exact h3 q.1 q.2
      · cases s
        · change 0 ≤ ∑ i, x.2 (G.sel i) - G.α
          linarith [h2.1]
        · change 0 ≤ G.β - ∑ i, x.2 (G.sel i)
          linarith [h2.2]
    · intro q
      exact h4 q.1 q.2
  · rintro ⟨ξ, η, hg, hh, hb⟩
    refine ⟨hb, (GDP.feasible_iff_exists_slacks _ _ _ hα hβ).mpr
      ⟨fun i k => ξ ⟨i, k⟩, fun i k => η ⟨i, k⟩, fun i => ?_, ⟨?_, ?_⟩,
        fun i k => hg (Sum.inl ⟨i, k⟩), fun i k => hh ⟨i, k⟩⟩⟩
    · exact (binary_equation_iff _).mpr (hb (G.sel i))
    · have h := hg (Sum.inr false)
      change 0 ≤ ∑ i, x.2 (G.sel i) - G.α at h
      linarith
    · have h := hg (Sum.inr true)
      change 0 ≤ G.β - ∑ i, x.2 (G.sel i) at h
      linarith

section Point
variable {G} {z : Space (Cont C M L) B}

theorem selector_binary (hz : z ∈ G.ref.feasible) : Binary (fun i => z.2 (G.sel i)) :=
  fun i => hz.2.2 (G.sel i)

theorem selector_sum (hα : 0 < G.α ∧ G.α < 1) (hβ : 1 < G.β ∧ G.β < 2)
    (hz : z ∈ G.ref.feasible) : ∑ i, z.2 (G.sel i) = 1 := by
  have h1 := hz.1 (Sum.inr false)
  have h2 := hz.1 (Sum.inr true)
  change 0 ≤ ∑ i, z.2 (G.sel i) - G.α at h1
  change 0 ≤ G.β - ∑ i, z.2 (G.sel i) at h2
  exact GDP.selector_sum_eq_one _ (selector_binary hz) hα hβ ⟨by linarith, by linarith⟩

/-- Exactly one disjunct is selected. -/
theorem exists_selected (hα : 0 < G.α ∧ G.α < 1) (hβ : 1 < G.β ∧ G.β < 2)
    (hz : z ∈ G.ref.feasible) : ∃ i, z.2 (G.sel i) = 1 :=
  (GDP.unique_selector _ (selector_binary hz) (selector_sum hα hβ hz)).exists

/-- The selector bounds `prob:GDP_ref_alpha_beta` are inactive. -/
theorem selector_inactive (hα : 0 < G.α ∧ G.α < 1) (hβ : 1 < G.β ∧ G.β < 2)
    (hz : z ∈ G.ref.feasible) (s : Bool) : 0 < G.ref.inequality (Sum.inr s) z := by
  have hs := selector_sum hα hβ hz
  cases s
  · change 0 < ∑ i, z.2 (G.sel i) - G.α
    linarith [hα.2]
  · change 0 < G.β - ∑ i, z.2 (G.sel i)
    linarith [hβ.1]

/-- The slack coefficient `1 - x_j` is `0` for the selected disjunct ... -/
theorem coeff_selected {i : D} (hi : z.2 (G.sel i) = 1) : 1 - z.2 (G.sel i) = 0 := by
  rw [hi]
  norm_num

/-- ... and `1` for every other disjunct. -/
theorem coeff_other (hα : 0 < G.α ∧ G.α < 1) (hβ : 1 < G.β ∧ G.β < 2)
    (hz : z ∈ G.ref.feasible) {i : D} (hi : z.2 (G.sel i) = 1) {j : D} (hj : j ≠ i) :
    1 - z.2 (G.sel j) = 1 := by
  have hu := GDP.unique_selector _ (selector_binary hz) (selector_sum hα hβ hz)
  rcases hz.2.2 (G.sel j) with h | h
  · rw [h]
    norm_num
  · exact absurd (hu.unique h hi) hj

theorem coeff_binary (hz : z ∈ G.ref.feasible) (j : D) :
    1 - z.2 (G.sel j) = 0 ∨ 1 - z.2 (G.sel j) = 1 := by
  rcases hz.2.2 (G.sel j) with h | h <;> rw [h] <;> norm_num

end Point

/-! ### Derivatives in continuous directions -/

/-- The original continuous part `x_C` of a continuous direction `(d_C, d_ξ, d_η)`. -/
def contPart (d : Cont C M L → ℝ) : C → ℝ := fun c => d (Sum.inl c)

/-- `orig` as a continuous linear map. -/
def origL : Space (Cont C M L) B →L[ℝ] Space C B :=
  ((ContinuousLinearMap.pi fun c : C =>
      (ContinuousLinearMap.proj (Sum.inl c) : (Cont C M L → ℝ) →L[ℝ] ℝ)).comp
    (ContinuousLinearMap.fst ℝ (Cont C M L → ℝ) (B → ℝ))).prod
    (ContinuousLinearMap.snd ℝ (Cont C M L → ℝ) (B → ℝ))

theorem origL_apply (z : Space (Cont C M L) B) : origL z = orig z := rfl

/-- Derivative of `φ(x) + (1 - x_j) s` where `s` is a continuous coordinate. -/
theorem hasFDerivAt_slackConstraint {φ : Space C B → ℝ} {z : Space (Cont C M L) B}
    (hφ : DifferentiableAt ℝ φ (orig z)) (j : B) (s : Cont C M L) :
    ∃ L' : Space (Cont C M L) B →L[ℝ] ℝ,
      HasFDerivAt (fun y => φ (orig y) + (1 - y.2 j) * y.1 s) L' z ∧
      ∀ d : Cont C M L → ℝ,
        L' (d, 0) = fderiv ℝ φ (orig z) (contPart d, 0) + (1 - z.2 j) * d s := by
  let pB : Space (Cont C M L) B →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j : (B → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ (Cont C M L → ℝ) (B → ℝ))
  let pS : Space (Cont C M L) B →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj s : (Cont C M L → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ (Cont C M L → ℝ) (B → ℝ))
  have h1 : HasFDerivAt (fun y => φ (origL y)) ((fderiv ℝ φ (orig z)).comp origL) z :=
    hφ.hasFDerivAt.comp z origL.hasFDerivAt
  have h2 := ((hasFDerivAt_const (1 : ℝ) z).sub pB.hasFDerivAt).mul pS.hasFDerivAt
  refine ⟨_, h1.add h2, fun d => ?_⟩
  have ho : origL ((d, 0) : Space (Cont C M L) B) = (contPart d, 0) := rfl
  simp only [add_apply, ContinuousLinearMap.comp_apply, ho, smul_apply, sub_apply,
    smul_eq_mul]
  simp [pB, pS]

/-- The continuous row of a disjunct inequality of `prob:GDP_ref`. -/
theorem dg_apply {z : Space (Cont C M L) B} (q : Σ i, M i)
    (hd : DifferentiableAt ℝ (G.g q.1 q.2) (orig z)) (d : Cont C M L → ℝ) :
    G.ref.dg z (Sum.inl q) (d, 0) =
      fderiv ℝ (G.g q.1 q.2) (orig z) (contPart d, 0) +
        (1 - z.2 (G.sel q.1)) * d (Sum.inr (Sum.inl q)) := by
  obtain ⟨L', hL, hv⟩ := hasFDerivAt_slackConstraint hd (G.sel q.1) (Sum.inr (Sum.inl q))
  have hf : G.ref.dg z (Sum.inl q) = L' := hL.fderiv
  rw [hf, hv]

/-- The continuous row of a disjunct equality of `prob:GDP_ref`. -/
theorem dh_apply {z : Space (Cont C M L) B} (q : Σ i, L i)
    (hd : DifferentiableAt ℝ (G.h q.1 q.2) (orig z)) (d : Cont C M L → ℝ) :
    G.ref.dh z q (d, 0) =
      fderiv ℝ (G.h q.1 q.2) (orig z) (contPart d, 0) +
        (1 - z.2 (G.sel q.1)) * d (Sum.inr (Sum.inr q)) := by
  obtain ⟨L', hL, hv⟩ := hasFDerivAt_slackConstraint hd (G.sel q.1) (Sum.inr (Sum.inr q))
  have hf : G.ref.dh z q = L' := hL.fderiv
  rw [hf, hv]

/-! ### The constraint qualifications at a feasible point -/

section CQ
variable {G} {z : Space (Cont C M L) B}

/-- The point of the selected disjunct's MBNLP is feasible. -/
theorem selected_feasible (hz : z ∈ G.ref.feasible) {i : D} (hi : z.2 (G.sel i) = 1) :
    orig z ∈ (G.selected i).feasible := by
  refine ⟨fun k => ?_, fun k => ?_, hz.2.2⟩
  · have h := hz.1 (Sum.inl ⟨i, k⟩)
    change 0 ≤ G.g i k (orig z) + (1 - z.2 (G.sel i)) * _ at h
    rwa [coeff_selected hi, zero_mul, add_zero] at h
  · have h := hz.2.1 ⟨i, k⟩
    change G.h i k (orig z) + (1 - z.2 (G.sel i)) * _ = 0 at h
    rwa [coeff_selected hi, zero_mul, add_zero] at h

/-- Active constraints of the selected disjunct are active in `prob:GDP_ref`. -/
theorem selected_active {i : D} (hi : z.2 (G.sel i) = 1) (k : M i)
    (hk : G.g i k (orig z) = 0) : G.ref.inequality (Sum.inl ⟨i, k⟩) z = 0 := by
  change G.g i k (orig z) + (1 - z.2 (G.sel i)) * _ = 0
  rw [coeff_selected hi, zero_mul, add_zero]
  exact hk

theorem active_selected {i : D} (hi : z.2 (G.sel i) = 1) (k : M i)
    (hk : G.ref.inequality (Sum.inl ⟨i, k⟩) z = 0) : G.g i k (orig z) = 0 := by
  change G.g i k (orig z) + (1 - z.2 (G.sel i)) * _ = 0 at hk
  rwa [coeff_selected hi, zero_mul, add_zero] at hk

variable (hα : 0 < G.α ∧ G.α < 1) (hβ : 1 < G.β ∧ G.β < 2) (hz : z ∈ G.ref.feasible)
  {i : D} (hi : z.2 (G.sel i) = 1)
  (hdg : ∀ q : Σ j, M j, DifferentiableAt ℝ (G.g q.1 q.2) (orig z))
  (hdh : ∀ q : Σ j, L j, DifferentiableAt ℝ (G.h q.1 q.2) (orig z))
include hα hβ hz hi hdg hdh

/-- `remark:GDP`: C-LICQ of the selected disjunct implies C-LICQ of `prob:GDP_ref`. -/
theorem cclicq (hcq : (G.selected i).CLICQ (orig z)) : G.ref.CLICQ z := by
  classical
  apply linearIndependent_of_forall_exists
  intro t
  let t' : (G.selected i).Active (orig z) ⊕ L i → ℝ :=
    Sum.elim (fun k => t (Sum.inl ⟨Sum.inl ⟨i, k.1⟩, selected_active hi k.1 k.2⟩))
      (fun k => t (Sum.inr ⟨i, k⟩))
  obtain ⟨c, hc⟩ := rows_surjective _ hcq t'
  have hc' (r : (G.selected i).Active (orig z) ⊕ L i) :
      (G.selected i).continuousRows (orig z) r c = t' r := congrFun hc r
  let gv (q : Σ j, M j) : ℝ := fderiv ℝ (G.g q.1 q.2) (orig z) (c, 0)
  let hv (q : Σ j, L j) : ℝ := fderiv ℝ (G.h q.1 q.2) (orig z) (c, 0)
  let u : (Σ j, M j) → ℝ := fun q =>
    if hq : G.ref.inequality (Sum.inl q) z = 0 then t (Sum.inl ⟨Sum.inl q, hq⟩) - gv q else 0
  let w : (Σ j, L j) → ℝ := fun q => t (Sum.inr q) - hv q
  refine ⟨Sum.elim c (Sum.elim u w), ?_⟩
  rintro (⟨q | s, hqa⟩ | q)
  · change G.ref.dg z (Sum.inl q) (Sum.elim c (Sum.elim u w), 0) = _
    rw [dg_apply G q (hdg q)]
    change gv q + (1 - z.2 (G.sel q.1)) * u q = _
    obtain ⟨j, k⟩ := q
    by_cases hj : j = i
    · subst hj
      rw [coeff_selected hi, zero_mul, add_zero]
      exact hc' (Sum.inl ⟨k, active_selected hi k hqa⟩)
    · rw [coeff_other hα hβ hz hi hj, one_mul]
      simp only [u, hqa, ↓reduceDIte]
      ring
  · exact absurd hqa (selector_inactive hα hβ hz s).ne'
  · change G.ref.dh z q (Sum.elim c (Sum.elim u w), 0) = _
    rw [dh_apply G q (hdh q)]
    change hv q + (1 - z.2 (G.sel q.1)) * w q = _
    obtain ⟨j, k⟩ := q
    by_cases hj : j = i
    · subst hj
      rw [coeff_selected hi, zero_mul, add_zero]
      exact hc' (Sum.inr k)
    · rw [coeff_other hα hβ hz hi hj, one_mul]
      simp only [w]
      ring

/-- `remark:GDP`: C-MFCQ of the selected disjunct implies C-MFCQ of `prob:GDP_ref`. -/
theorem ccmfcq (hcq : (G.selected i).CMFCQ (orig z)) : G.ref.CMFCQ z := by
  classical
  obtain ⟨hlin, v, hv0, hvpos⟩ := hcq
  refine ⟨?_, ?_⟩
  · apply linearIndependent_of_forall_exists
    intro t
    obtain ⟨c, hc⟩ := rows_surjective _ hlin (fun k => t ⟨i, k⟩)
    refine ⟨Sum.elim c (Sum.elim 0
      (fun q => t q - fderiv ℝ (G.h q.1 q.2) (orig z) (c, 0))), ?_⟩
    intro q
    change G.ref.dh z q (_, 0) = t q
    rw [dh_apply G q (hdh q)]
    obtain ⟨j, k⟩ := q
    change fderiv ℝ (G.h j k) (orig z) (c, 0) + (1 - z.2 (G.sel j)) *
      (t ⟨j, k⟩ - fderiv ℝ (G.h j k) (orig z) (c, 0)) = t ⟨j, k⟩
    by_cases hj : j = i
    · subst hj
      rw [coeff_selected hi, zero_mul, add_zero]
      exact congrFun hc k
    · rw [coeff_other hα hβ hz hi hj]
      ring
  · refine ⟨Sum.elim v (Sum.elim (fun q => 1 - fderiv ℝ (G.g q.1 q.2) (orig z) (v, 0))
      (fun q => -fderiv ℝ (G.h q.1 q.2) (orig z) (v, 0))), ?_, ?_⟩
    · intro q
      rw [dh_apply G q (hdh q)]
      obtain ⟨j, k⟩ := q
      change fderiv ℝ (G.h j k) (orig z) (v, 0) + (1 - z.2 (G.sel j)) *
        (-fderiv ℝ (G.h j k) (orig z) (v, 0)) = 0
      by_cases hj : j = i
      · subst hj
        rw [coeff_selected hi, zero_mul, add_zero]
        exact hv0 k
      · rw [coeff_other hα hβ hz hi hj]
        ring
    · rintro ⟨q | s, hqa⟩
      · change 0 < G.ref.dg z (Sum.inl q) (_, 0)
        rw [dg_apply G q (hdg q)]
        obtain ⟨j, k⟩ := q
        change 0 < fderiv ℝ (G.g j k) (orig z) (v, 0) + (1 - z.2 (G.sel j)) *
          (1 - fderiv ℝ (G.g j k) (orig z) (v, 0))
        by_cases hj : j = i
        · subst hj
          rw [coeff_selected hi, zero_mul, add_zero]
          exact hvpos ⟨k, active_selected hi k hqa⟩
        · rw [coeff_other hα hβ hz hi hj]
          linarith
      · exact absurd hqa (selector_inactive hα hβ hz s).ne'

/-- `remark:GDP`: C-ACQ of the selected disjunct implies C-ACQ of `prob:GDP_ref`.
The nonselected disjuncts only bound or determine their own slacks. -/
theorem ccacq (hcq : (G.selected i).CACQ (orig z)) : G.ref.CACQ z := by
  classical
  have hdiffg (q : Σ j, M j) : DifferentiableAt ℝ (G.ref.inequality (Sum.inl q)) z := by
    obtain ⟨L', hL, -⟩ := hasFDerivAt_slackConstraint (hdg q) (G.sel q.1) (Sum.inr (Sum.inl q))
    exact hL.differentiableAt
  have hdiffh (q : Σ j, L j) : DifferentiableAt ℝ (G.ref.equality q) z := by
    obtain ⟨L', hL, -⟩ := hasFDerivAt_slackConstraint (hdh q) (G.sel q.1) (Sum.inr (Sum.inr q))
    exact hL.differentiableAt
  apply Set.Subset.antisymm
  · apply G.ref.fiber_tangent_subset hz
    · rintro ⟨q | s, hqa⟩
      · exact hdiffg q
      · exact absurd hqa (selector_inactive hα hβ hz s).ne'
    · exact hdiffh
  intro d hd
  -- the continuous part of `d` is linearized-feasible for the selected disjunct
  let dc : C → ℝ := contPart d
  have hdc : dc ∈ (G.selected i).continuousLinearizedCone (orig z) := by
    refine ⟨fun k => ?_, fun k => ?_⟩
    · have h := hd.1 ⟨Sum.inl ⟨i, k.1⟩, selected_active hi k.1 k.2⟩
      change 0 ≤ G.ref.dg z (Sum.inl ⟨i, k.1⟩) (d, 0) at h
      rw [dg_apply G _ (hdg _), coeff_selected hi, zero_mul, add_zero] at h
      exact h
    · have h := hd.2 ⟨i, k⟩
      rw [dh_apply G _ (hdh _), coeff_selected hi, zero_mul, add_zero] at h
      exact h
  let S : Set (C → ℝ) := (G.selected i).fiber z.2
  have hT : dc ∈ posTangentConeAt S (contPart z.1) := by
    have h : posTangentConeAt ((G.selected i).fiber (orig z).2) (orig z).1 =
        (G.selected i).continuousLinearizedCone (orig z) := hcq
    change dc ∈ posTangentConeAt ((G.selected i).fiber (orig z).2) (orig z).1
    rw [h]
    exact hdc
  -- a differentiable lift from (selected fiber) × (free slacks) × (orthant)
  let κ : (Σ j, M j) → ℝ := fun q => 1 - z.2 (G.sel q.1)
  let κ' : (Σ j, L j) → ℝ := fun q => 1 - z.2 (G.sel q.1)
  let ψ : ((C → ℝ) × (Cont C M L → ℝ)) × ((Σ j, M j) → ℝ) → (Cont C M L → ℝ) :=
    fun y => Sum.elim y.1.1 (Sum.elim
      (fun q => κ q * (y.2 q - G.g q.1 q.2 (y.1.1, z.2)) +
        (1 - κ q) * y.1.2 (Sum.inr (Sum.inl q)))
      (fun q => κ' q * (-G.h q.1 q.2 (y.1.1, z.2)) +
        (1 - κ' q) * y.1.2 (Sum.inr (Sum.inr q))))
  let A : Set (((C → ℝ) × (Cont C M L → ℝ)) × ((Σ j, M j) → ℝ)) :=
    (S ×ˢ (univ : Set (Cont C M L → ℝ))) ×ˢ {u | ∀ q, 0 ≤ u q}
  let u0 : (Σ j, M j) → ℝ := fun q => G.ref.inequality (Sum.inl q) z
  let y0 : ((C → ℝ) × (Cont C M L → ℝ)) × ((Σ j, M j) → ℝ) := ((contPart z.1, z.1), u0)
  let du : (Σ j, M j) → ℝ := fun q => G.ref.dg z (Sum.inl q) (d, 0)
  let dir : ((C → ℝ) × (Cont C M L → ℝ)) × ((Σ j, M j) → ℝ) := ((dc, d), du)
  have hκ (q : Σ j, M j) : κ q = 0 ∨ κ q = 1 := coeff_binary hz q.1
  have hκ' (q : Σ j, L j) : κ' q = 0 ∨ κ' q = 1 := coeff_binary hz q.1
  -- the base point is mapped to `z`
  have hψ0 : ψ y0 = z.1 := by
    funext r
    rcases r with c0 | q | q
    · rfl
    · change κ q * ((G.g q.1 q.2 (orig z) + κ q * z.1 (Sum.inr (Sum.inl q))) -
        G.g q.1 q.2 (orig z)) + (1 - κ q) * z.1 (Sum.inr (Sum.inl q)) =
          z.1 (Sum.inr (Sum.inl q))
      rcases hκ q with h | h <;> rw [h] <;> ring
    · have he : G.h q.1 q.2 (orig z) + κ' q * z.1 (Sum.inr (Sum.inr q)) = 0 := hz.2.1 q
      change κ' q * (-G.h q.1 q.2 (orig z)) + (1 - κ' q) * z.1 (Sum.inr (Sum.inr q)) =
        z.1 (Sum.inr (Sum.inr q))
      rcases hκ' q with h | h <;> rw [h] at he ⊢ <;> linarith
  -- the lift maps into the continuous fiber of `prob:GDP_ref`
  have hmaps : ψ '' A ⊆ G.ref.fiber z.2 := by
    rintro _ ⟨y, hy, rfl⟩
    have hS : (y.1.1, z.2) ∈ (G.selected i).feasible := hy.1.1
    refine ⟨?_, fun q => ?_, hz.2.2⟩
    · rintro (q | s)
      · change 0 ≤ G.g q.1 q.2 (y.1.1, z.2) + κ q * (κ q * (y.2 q - G.g q.1 q.2 (y.1.1, z.2)) +
          (1 - κ q) * y.1.2 (Sum.inr (Sum.inl q)))
        obtain ⟨j, k⟩ := q
        by_cases hj : j = i
        · subst hj
          have h0 : κ ⟨j, k⟩ = 0 := coeff_selected hi
          rw [h0, zero_mul, add_zero]
          exact hS.1 k
        · have h1 : κ ⟨j, k⟩ = 1 := coeff_other hα hβ hz hi hj
          rw [h1]
          have := hy.2 ⟨j, k⟩
          linarith
      · exact hz.1 (Sum.inr s)
    · change G.h q.1 q.2 (y.1.1, z.2) + κ' q * (κ' q * (-G.h q.1 q.2 (y.1.1, z.2)) +
        (1 - κ' q) * y.1.2 (Sum.inr (Sum.inr q))) = 0
      obtain ⟨j, k⟩ := q
      by_cases hj : j = i
      · subst hj
        have h0 : κ' ⟨j, k⟩ = 0 := coeff_selected hi
        rw [h0, zero_mul, add_zero]
        exact hS.2.1 k
      · have h1 : κ' ⟨j, k⟩ = 1 := coeff_other hα hβ hz hi hj
        rw [h1]
        ring
  -- the chosen direction is tangent to `A`
  have hy0 : y0.1 ∈ S ×ˢ (univ : Set (Cont C M L → ℝ)) :=
    ⟨selected_feasible hz hi, mem_univ _⟩
  have hdir : dir ∈ posTangentConeAt A y0 := by
    apply mem_tangent_prod_orthant hy0 (fun q => hz.1 (Sum.inl q))
    · rw [tangent_prod_univ_eq hy0.1 y0.1.2]
      exact ⟨hT, mem_univ _⟩
    · intro q hq
      exact hd.1 ⟨Sum.inl q, hq⟩
  -- coordinatewise derivatives of the lift
  have hfixy : HasFDerivAt (fun y : ((C → ℝ) × (Cont C M L → ℝ)) × ((Σ j, M j) → ℝ) =>
      ((y.1.1, z.2) : Space C B))
      ((ContinuousLinearMap.inl ℝ (C → ℝ) (B → ℝ)).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))) y0 :=
    (Problem.hasStrictFDerivAt_fix_binary (orig z)).hasFDerivAt.comp y0
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).hasFDerivAt
  have hcoord (r : Cont C M L) : ∃ Lr : (((C → ℝ) × (Cont C M L → ℝ)) × ((Σ j, M j) → ℝ))
      →L[ℝ] ℝ, HasFDerivAt (fun y => ψ y r) Lr y0 ∧ Lr dir = d r := by
    rcases r with c0 | q | q
    · let Lc : (((C → ℝ) × (Cont C M L → ℝ)) × ((Σ j, M j) → ℝ)) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj c0 : (C → ℝ) →L[ℝ] ℝ).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))
      exact ⟨Lc, Lc.hasFDerivAt, rfl⟩
    · have hu := ((ContinuousLinearMap.proj q : ((Σ j, M j) → ℝ) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ ((C → ℝ) × (Cont C M L → ℝ)) _)).hasFDerivAt (x := y0)
      have he := ((ContinuousLinearMap.proj (Sum.inr (Sum.inl q)) :
        (Cont C M L → ℝ) →L[ℝ] ℝ).comp ((ContinuousLinearMap.snd ℝ _ _).comp
          (ContinuousLinearMap.fst ℝ _ _))).hasFDerivAt (x := y0)
      have hgq := (hdg q).hasFDerivAt.comp y0 hfixy
      refine ⟨_, ((hu.sub hgq).const_mul (κ q)).add (he.const_mul (1 - κ q)), ?_⟩
      have hrow : du q = fderiv ℝ (G.g q.1 q.2) (orig z) (dc, 0) +
          κ q * d (Sum.inr (Sum.inl q)) := dg_apply G q (hdg q) d
      simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
        smul_eq_mul]
      change κ q * (du q - fderiv ℝ (G.g q.1 q.2) (orig z) (dc, 0)) +
        (1 - κ q) * d (Sum.inr (Sum.inl q)) = d (Sum.inr (Sum.inl q))
      rw [hrow]
      rcases hκ q with h | h <;> rw [h] <;> ring
    · have he := ((ContinuousLinearMap.proj (Sum.inr (Sum.inr q)) :
        (Cont C M L → ℝ) →L[ℝ] ℝ).comp ((ContinuousLinearMap.snd ℝ _ _).comp
          (ContinuousLinearMap.fst ℝ _ _))).hasFDerivAt (x := y0)
      have hhq := (hdh q).hasFDerivAt.comp y0 hfixy
      refine ⟨_, (hhq.neg.const_mul (κ' q)).add (he.const_mul (1 - κ' q)), ?_⟩
      have hrow : fderiv ℝ (G.h q.1 q.2) (orig z) (dc, 0) +
          κ' q * d (Sum.inr (Sum.inr q)) = 0 := by
        rw [← dh_apply G q (hdh q) d]
        exact hd.2 q
      simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
        smul_eq_mul]
      change κ' q * (-fderiv ℝ (G.h q.1 q.2) (orig z) (dc, 0)) +
        (1 - κ' q) * d (Sum.inr (Sum.inr q)) = d (Sum.inr (Sum.inr q))
      rcases hκ' q with h | h <;> rw [h] at hrow ⊢ <;> linarith
  have hψd : DifferentiableAt ℝ ψ y0 :=
    differentiableAt_pi.mpr fun r => (hcoord r).choose_spec.1.differentiableAt
  have hψ := hψd.hasFDerivAt
  have hdirψ : fderiv ℝ ψ y0 dir = d := by
    funext r
    obtain ⟨Lr, hLr, hv⟩ := hcoord r
    have hu := (hasFDerivAt_pi'.mp hψ r).unique hLr
    rw [← hv, ← hu]
    rfl
  have ht := posTangentConeAt_mono hmaps (mapsTo_positive_tangent hψ A hdir)
  rw [hψ0, hdirψ] at ht
  exact ht

/-- **`remark:GDP`, final claim (LICQ).** If C-LICQ holds for the constraints of
the selected disjunct, then LICQ holds for `prob:GDP_ref`. -/
theorem licq (hcq : (G.selected i).CLICQ (orig z)) : G.ref.LICQ z :=
  G.ref.licq_of_clicq hz (cclicq hα hβ hz hi hdg hdh hcq)

/-- **`remark:GDP`, final claim (MFCQ).** -/
theorem mfcq (hcq : (G.selected i).CMFCQ (orig z)) : G.ref.MFCQ z :=
  G.ref.mfcq_of_cmfcq hz (ccmfcq hα hβ hz hi hdg hdh hcq)

/-- **`remark:GDP`, final claim (ACQ).** -/
theorem acq (hcq : (G.selected i).CACQ (orig z)) : G.ref.ACQ z :=
  G.ref.acq_of_cacq hz (ccacq hα hβ hz hi hdg hdh hcq)

end CQ

end Data
end GDPRef
end ContinuousReformulation
