import ContinuousReformulation.MultiplierElimination

/-! # Binary-only constraints

Source: `remark:binary_only`. This file proves the rank/direction obstruction
caused by a zero continuous row and the existence of a uniform relaxation
margin on any finite set of binary assignments.
-/

noncomputable section
open Set
open scoped BigOperators
set_option linter.unusedSectionVars false
namespace ContinuousReformulation

/-- A positive margin smaller than every nonzero constraint violation exists
on a finite set. This applies, in particular, to `B → Bool`. -/
theorem exists_finite_gap {U : Type*} [Fintype U] (c : U → ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ u, c u ≠ 0 → θ < |c u| := by
  classical
  let s := Finset.univ.filter (fun u => c u ≠ 0)
  by_cases hs : s.Nonempty
  · obtain ⟨i, hi, hmin⟩ := s.exists_min_image (fun u => |c u|) hs
    have hp : 0 < |c i| := abs_pos.mpr (Finset.mem_filter.mp hi).2
    refine ⟨|c i| / 2, by positivity, ?_⟩
    intro u hu
    have hmu : |c i| ≤ |c u| := hmin u (by simp [s, hu])
    linarith
  · refine ⟨1, by norm_num, ?_⟩
    intro u hu
    exact False.elim (hs ⟨u, by simp [s, hu]⟩)

theorem binary_iff_bool_lift {B : Type*} (b : B → ℝ) :
    Binary b ↔ ∃ u : B → Bool, b = fun i => if u i then 1 else 0 := by
  classical
  constructor
  · intro hb
    refine ⟨(fun i => decide (b i = 1)), ?_⟩
    funext i
    rcases hb i with hi | hi <;> simp [hi]
  · rintro ⟨u, rfl⟩
    intro i
    cases u i <;> simp

/-- The uniform gap on the paper's actual real-valued binary cube. -/
theorem exists_binary_gap {B : Type*} [Fintype B] (c : (B → ℝ) → ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ b, Binary b → c b ≠ 0 → θ < |c b| := by
  classical
  obtain ⟨θ, hθ, hg⟩ := exists_finite_gap
    (fun u : B → Bool => c (fun i => if u i then 1 else 0))
  refine ⟨θ, hθ, ?_⟩
  intro b hb hne
  obtain ⟨u, rfl⟩ := (binary_iff_bool_lift b).mp hb
  exact hg u hne

theorem relaxed_inequality_iff {θ c : ℝ} (hθ : 0 < θ)
    (hgap : c < 0 → θ < |c|) : 0 ≤ c ↔ -θ ≤ c := by
  constructor
  · intro hc
    linarith
  · intro hc
    by_contra hn
    have hneg : c < 0 := lt_of_not_ge hn
    have hg := hgap hneg
    rw [abs_of_neg hneg] at hg
    linarith

theorem relaxed_equality_iff {θ c : ℝ} (hθ : 0 < θ)
    (hgap : c ≠ 0 → θ < |c|) : c = 0 ↔ -θ ≤ c ∧ c ≤ θ := by
  constructor
  · rintro rfl
    constructor <;> linarith
  · intro hc
    by_contra hn
    have hg := hgap hn
    have hab : |c| ≤ θ := abs_le.mpr hc
    linarith

/-- The relaxed inequality `c + θ ≥ 0` is inactive wherever `c ≥ 0` holds. -/
theorem relaxed_inequality_inactive {θ c : ℝ} (hθ : 0 < θ) (hc : 0 ≤ c) : 0 < c + θ := by
  linarith

/-- Both relaxed inequalities `θ - c ≥ 0` and `c + θ ≥ 0` of a relaxed equality
are inactive wherever `c = 0` holds. -/
theorem relaxed_equality_inactive {θ c : ℝ} (hθ : 0 < θ) (hc : c = 0) :
    0 < θ - c ∧ 0 < c + θ := by
  subst hc
  constructor <;> linarith

namespace Problem
variable {C B I J : Type*} [Fintype C] [Fintype B] [Fintype I] [Fintype J]
variable (P : Problem C B I J)

theorem cdg_eq_zero_of_constant_fiber {x : Space C B} (i : I)
    (hg : HasFDerivAt (P.inequality i) (P.dg x i) x)
    (hc : ∀ c, P.inequality i (c, x.2) = P.inequality i x) : P.cdg x i = 0 := by
  have hd : HasFDerivAt (fun c => P.inequality i (c, x.2)) (P.cdg x i) x.1 :=
    hg.comp x.1 (hasStrictFDerivAt_fix_binary x).hasFDerivAt
  have he : (fun c => P.inequality i (c, x.2)) = (fun _ => P.inequality i x) := funext hc
  rw [he] at hd
  exact hd.unique (hasFDerivAt_const _ _)

theorem cdh_eq_zero_of_constant_fiber {x : Space C B} (j : J)
    (hh : HasFDerivAt (P.equality j) (P.dh x j) x)
    (hc : ∀ c, P.equality j (c, x.2) = P.equality j x) : P.cdh x j = 0 := by
  have hd : HasFDerivAt (fun c => P.equality j (c, x.2)) (P.cdh x j) x.1 :=
    hh.comp x.1 (hasStrictFDerivAt_fix_binary x).hasFDerivAt
  have he : (fun c => P.equality j (c, x.2)) = (fun _ => P.equality j x) := funext hc
  rw [he] at hd
  exact hd.unique (hasFDerivAt_const _ _)

theorem not_clicq_of_zero_row {x : Space C B} (i : P.Active x ⊕ J)
    (hi : P.continuousRows x i = 0) : ¬P.CLICQ x := by
  intro h
  exact h.ne_zero i hi

theorem not_cmfcq_of_zero_active_inequality {x : Space C B} (i : P.Active x)
    (hi : P.cdg x i.1 = 0) : ¬P.CMFCQ x := by
  rintro ⟨_, d, _, hg⟩
  have he : P.dg x i.1 (d, 0) = 0 :=
    congrArg (fun L : (C → ℝ) →L[ℝ] ℝ => L d) hi
  have hp := hg i
  rw [he] at hp
  exact lt_irrefl 0 hp

theorem not_cmfcq_of_zero_equality {x : Space C B} (j : J)
    (hj : P.cdh x j = 0) : ¬P.CMFCQ x := by
  rintro ⟨h, _⟩
  exact h.ne_zero j hj

/-- The block-Jacobian obstruction from a row with zero continuous restriction. -/
theorem block_not_independent_of_zero {A : Type*} [Fintype A]
    {x : Space C B} (hx : x ∈ P.feasible) (r : A → StrongDual ℝ (Space C B))
    (i : A) (hi : (r i).comp (ContinuousLinearMap.inl ℝ (C → ℝ) (B → ℝ)) = 0) :
    ¬LinearIndependent ℝ (Sum.elim r (P.binaryRow x)) := by
  classical
  intro hcq
  let q := r i
  have hq : q = ∑ b, P.binaryMultipliers x q b • P.binaryRow x b :=
    P.functional_binary_decomposition hx q hi
  let delta : A → ℝ := Pi.single i 1
  let a : A ⊕ B → ℝ := Sum.elim delta (fun b => -P.binaryMultipliers x q b)
  have hneg : (∑ b, -P.binaryMultipliers x q b • P.binaryRow x b) =
      -(∑ b, P.binaryMultipliers x q b • P.binaryRow x b) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro b _
    module
  have he : ∑ j, a j • (Sum.elim r (P.binaryRow x)) j = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [a, Sum.elim_inl, Sum.elim_inr]
    have hsingle : (∑ j : A, delta j • r j) = q := by
      simp [delta, Pi.single_apply, ite_smul, q]
    rw [hsingle, hneg, ← hq, add_neg_cancel]
  have hz := Fintype.linearIndependent_iff.mp hcq a he (Sum.inl i)
  simp [a, delta] at hz

/-- A zero continuous row prevents LICQ of the continuous reformulation. -/
theorem not_licq_of_zero_continuous_row {x : Space C B} (hx : x ∈ P.feasible)
    (i : P.Active x ⊕ J) (hi : P.continuousRows x i = 0) : ¬P.LICQ x := by
  classical
  exact P.block_not_independent_of_zero hx (P.originalRows x) i hi

theorem not_mfcq_of_zero_active_inequality {x : Space C B} (hx : x ∈ P.feasible)
    (i : P.Active x) (hi : P.cdg x i.1 = 0) : ¬P.MFCQ x := by
  rintro ⟨_, d, he, hg⟩
  have hz : d.2 = 0 := by
    funext b
    have hb : (1 - 2 * x.2 b) * d.2 b = 0 := he (Sum.inr b)
    exact (mul_eq_zero.mp hb).resolve_left (binary_slope_ne_zero (hx.2.2 b))
  have heq : d = (d.1, 0) := Prod.ext rfl hz
  have hzero : P.dg x i.1 d = 0 := by
    rw [heq]
    exact congrArg (fun L : (C → ℝ) →L[ℝ] ℝ => L d.1) hi
  have hp := hg i
  rw [hzero] at hp
  exact lt_irrefl 0 hp

theorem not_mfcq_of_zero_equality {x : Space C B} (hx : x ∈ P.feasible)
    (j : J) (hj : P.cdh x j = 0) : ¬P.MFCQ x := by
  rintro ⟨hh, _⟩
  exact P.block_not_independent_of_zero hx (P.dh x) j hj hh

/-- An active constraint that does not vary with `x_C` near the fiber violates
C-LICQ and C-MFCQ (first part of `remark:binary_only`). -/
theorem not_clicq_cmfcq_of_constant_fiber {x : Space C B} (i : P.Active x)
    (hg : HasFDerivAt (P.inequality i.1) (P.dg x i.1) x)
    (hc : ∀ c, P.inequality i.1 (c, x.2) = P.inequality i.1 x) :
    ¬P.CLICQ x ∧ ¬P.CMFCQ x := by
  have hz := P.cdg_eq_zero_of_constant_fiber i.1 hg hc
  exact ⟨P.not_clicq_of_zero_row (Sum.inl i) hz, P.not_cmfcq_of_zero_active_inequality i hz⟩

section Extension
variable {K L : Type*} [Fintype K] [Fintype L]

/-- `P` with additional inequality constraints `g₀ ≥ 0` and equality constraints `h₀ = 0`. -/
def addConstraints (g₀ : K → Space C B → ℝ) (h₀ : L → Space C B → ℝ) :
    Problem C B (I ⊕ K) (J ⊕ L) where
  objective := P.objective
  inequality := Sum.elim P.inequality g₀
  equality := Sum.elim P.equality h₀

/-- `remark:binary_only`: constraints that are constant on the continuous fiber
`F_C(x_B)` (e.g. those depending only on `x_B`) do not affect C-ACQ. -/
theorem cacq_addConstraints_iff (g₀ : K → Space C B → ℝ) (h₀ : L → Space C B → ℝ)
    {x : Space C B} (hx : x ∈ (P.addConstraints g₀ h₀).feasible)
    (hgc : ∀ k c, g₀ k (c, x.2) = g₀ k x) (hhc : ∀ l c, h₀ l (c, x.2) = h₀ l x)
    (hdg : ∀ k, DifferentiableAt ℝ (g₀ k) x) (hdh : ∀ l, DifferentiableAt ℝ (h₀ l) x) :
    (P.addConstraints g₀ h₀).CACQ x ↔ P.CACQ x := by
  set Q := P.addConstraints g₀ h₀ with hQ
  have hg0 (k : K) : 0 ≤ g₀ k x := hx.1 (Sum.inr k)
  have hh0 (l : L) : h₀ l x = 0 := hx.2.1 (Sum.inr l)
  have hfiber : Q.fiber x.2 = P.fiber x.2 := by
    ext c
    change (c, x.2) ∈ Q.feasible ↔ (c, x.2) ∈ P.feasible
    constructor
    · rintro ⟨hg, hh, hb⟩
      exact ⟨fun i => hg (Sum.inl i), fun j => hh (Sum.inl j), hb⟩
    · rintro ⟨hg, hh, hb⟩
      refine ⟨?_, ?_, hb⟩
      · rintro (i | k)
        · exact hg i
        · change 0 ≤ g₀ k (c, x.2)
          rw [hgc]
          exact hg0 k
      · rintro (j | l)
        · exact hh j
        · change h₀ l (c, x.2) = 0
          rw [hhc]
          exact hh0 l
  have hzg (k : K) (d : C → ℝ) : Q.dg x (Sum.inr k) (d, 0) = 0 := by
    have hz := Q.cdg_eq_zero_of_constant_fiber (Sum.inr k) (hdg k).hasFDerivAt (hgc k)
    exact congrArg (fun φ : (C → ℝ) →L[ℝ] ℝ => φ d) hz
  have hzh (l : L) (d : C → ℝ) : Q.dh x (Sum.inr l) (d, 0) = 0 := by
    have hz := Q.cdh_eq_zero_of_constant_fiber (Sum.inr l) (hdh l).hasFDerivAt (hhc l)
    exact congrArg (fun φ : (C → ℝ) →L[ℝ] ℝ => φ d) hz
  have hlin : Q.continuousLinearizedCone x = P.continuousLinearizedCone x := by
    ext d
    constructor
    · rintro ⟨hg, hh⟩
      exact ⟨fun i => hg ⟨Sum.inl i.1, i.2⟩, fun j => hh (Sum.inl j)⟩
    · rintro ⟨hg, hh⟩
      refine ⟨?_, ?_⟩
      · rintro ⟨i | k, hi⟩
        · exact hg ⟨i, hi⟩
        · rw [hzg k d]
      · rintro (j | l)
        · exact hh j
        · exact hzh l d
  rw [CACQ, CACQ, hfiber, hlin]

/-- `P` with additional inequality constraints `g₀ ≥ 0`. -/
def addInequalities (g₀ : K → Space C B → ℝ) : Problem C B (I ⊕ K) J where
  objective := P.objective
  inequality := Sum.elim P.inequality g₀
  equality := P.equality

theorem addInequalities_active_bijective (g₀ : K → Space C B → ℝ) {x : Space C B}
    (hpos : ∀ k, 0 < g₀ k x) :
    Function.Bijective (Sum.map (fun i : P.Active x =>
      (⟨Sum.inl i.1, i.2⟩ : (P.addInequalities g₀).Active x)) (id : J → J)) := by
  constructor
  · rintro (⟨i, hi⟩ | j) (⟨i', hi'⟩ | j') h
    · simp only [Sum.map_inl, Sum.inl.injEq] at h
      have h2 : i = i' := Sum.inl_injective (congrArg Subtype.val h)
      subst h2
      rfl
    · simp at h
    · simp at h
    · simpa using h
  · rintro (⟨i | k, hi⟩ | j)
    · exact ⟨Sum.inl ⟨i, hi⟩, rfl⟩
    · exact absurd hi (hpos k).ne'
    · exact ⟨Sum.inr j, rfl⟩

/-- `remark:binary_only`: strictly inactive constraints, such as the relaxed
binary-only constraints, do not affect C-LICQ. -/
theorem clicq_addInequalities_iff (g₀ : K → Space C B → ℝ) {x : Space C B}
    (hpos : ∀ k, 0 < g₀ k x) :
    (P.addInequalities g₀).CLICQ x ↔ P.CLICQ x := by
  have h := linearIndependent_equiv (R := ℝ)
    (Equiv.ofBijective _ (P.addInequalities_active_bijective g₀ hpos))
    (f := (P.addInequalities g₀).continuousRows x)
  have hc : (P.addInequalities g₀).continuousRows x ∘
      (Equiv.ofBijective _ (P.addInequalities_active_bijective g₀ hpos)) =
      P.continuousRows x := by
    funext r
    rcases r with i | j <;> rfl
  rw [hc] at h
  exact h.symm

/-- `remark:binary_only`: strictly inactive constraints do not affect C-MFCQ. -/
theorem cmfcq_addInequalities_iff (g₀ : K → Space C B → ℝ) {x : Space C B}
    (hpos : ∀ k, 0 < g₀ k x) :
    (P.addInequalities g₀).CMFCQ x ↔ P.CMFCQ x := by
  constructor
  · rintro ⟨hl, d, hh, hg⟩
    exact ⟨hl, d, hh, fun i => hg ⟨Sum.inl i.1, i.2⟩⟩
  · rintro ⟨hl, d, hh, hg⟩
    refine ⟨hl, d, hh, ?_⟩
    rintro ⟨i | k, hi⟩
    · exact hg ⟨i, hi⟩
    · exact absurd hi (hpos k).ne'

/-- `remark:binary_only`: inequalities constant on the continuous fiber do not
affect C-ACQ. -/
theorem cacq_addInequalities_iff (g₀ : K → Space C B → ℝ) {x : Space C B}
    (hx : x ∈ (P.addInequalities g₀).feasible)
    (hgc : ∀ k c, g₀ k (c, x.2) = g₀ k x) (hdg : ∀ k, DifferentiableAt ℝ (g₀ k) x) :
    (P.addInequalities g₀).CACQ x ↔ P.CACQ x := by
  set Q := P.addInequalities g₀ with hQ
  have hg0 (k : K) : 0 ≤ g₀ k x := hx.1 (Sum.inr k)
  have hfiber : Q.fiber x.2 = P.fiber x.2 := by
    ext c
    change (c, x.2) ∈ Q.feasible ↔ (c, x.2) ∈ P.feasible
    constructor
    · rintro ⟨hg, hh, hb⟩
      exact ⟨fun i => hg (Sum.inl i), hh, hb⟩
    · rintro ⟨hg, hh, hb⟩
      refine ⟨?_, hh, hb⟩
      rintro (i | k)
      · exact hg i
      · change 0 ≤ g₀ k (c, x.2)
        rw [hgc]
        exact hg0 k
  have hzg (k : K) (d : C → ℝ) : Q.dg x (Sum.inr k) (d, 0) = 0 := by
    have hz := Q.cdg_eq_zero_of_constant_fiber (Sum.inr k) (hdg k).hasFDerivAt (hgc k)
    exact congrArg (fun φ : (C → ℝ) →L[ℝ] ℝ => φ d) hz
  have hlin : Q.continuousLinearizedCone x = P.continuousLinearizedCone x := by
    ext d
    constructor
    · rintro ⟨hg, hh⟩
      exact ⟨fun i => hg ⟨Sum.inl i.1, i.2⟩, hh⟩
    · rintro ⟨hg, hh⟩
      refine ⟨?_, hh⟩
      rintro ⟨i | k, hi⟩
      · exact hg ⟨i, hi⟩
      · rw [hzg k d]
  rw [CACQ, CACQ, hfiber, hlin]

end Extension

end Problem
end ContinuousReformulation
