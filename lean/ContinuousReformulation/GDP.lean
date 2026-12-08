import ContinuousReformulation.Model

/-! # The generalized-disjunctive feasibility reformulation

Source: `remark:GDP`. The data below are values of the disjunct constraints
at an arbitrary fixed point, so they may depend on all original variables.
Constraint index types may differ between disjuncts.
-/

noncomputable section
open Set
open scoped BigOperators
namespace ContinuousReformulation.GDP

variable {D : Type*} [Fintype D]

theorem binary_sum_card (b : D → ℝ) (hb : Binary b) :
    ∑ i, b i = ((Finset.univ.filter (fun i => b i = 1)).card : ℝ) := by
  classical
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [Nat.cast_one, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rcases hb i with hi | hi <;> simp [hi]

/-- Relaxing the selector equality to `α ≤ ∑ b ≤ β` preserves exactly one
selected disjunct when `0 < α < 1 < β < 2`. -/
theorem selector_sum_eq_one (b : D → ℝ) (hb : Binary b) {α β : ℝ}
    (hα : 0 < α ∧ α < 1) (hβ : 1 < β ∧ β < 2)
    (hs : α ≤ ∑ i, b i ∧ (∑ i, b i) ≤ β) : ∑ i, b i = 1 := by
  classical
  let k := (Finset.univ.filter (fun i => b i = 1)).card
  have hk : ∑ i, b i = (k : ℝ) := binary_sum_card b hb
  have hp : (0 : ℝ) < k := lt_of_lt_of_le hα.1 (hk ▸ hs.1)
  have hlt : (k : ℝ) < 2 := lt_of_le_of_lt (hk ▸ hs.2) hβ.2
  have hkpos : 0 < k := by exact_mod_cast hp
  have hklt : k < 2 := by exact_mod_cast hlt
  have hk1 : k = 1 := by omega
  simpa [hk1] using hk

theorem unique_selector (b : D → ℝ) (hb : Binary b) (hs : ∑ i, b i = 1) :
    ∃! i, b i = 1 := by
  classical
  let s := Finset.univ.filter (fun i => b i = 1)
  have hc : s.card = 1 := by
    have he := (binary_sum_card b hb).symm.trans hs
    exact_mod_cast he
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
  have him : i ∈ s := by rw [hi]; simp
  refine ⟨i, (Finset.mem_filter.mp him).2, ?_⟩
  intro j hj
  have hjm : j ∈ s := by simp [s, hj]
  simpa only [hi, Finset.mem_singleton] using hjm

variable {M L : D → Type*}

def feasible (b : D → ℝ) (g : ∀ i, M i → ℝ) (h : ∀ i, L i → ℝ) : Prop :=
  Binary b ∧ (∑ i, b i) = 1 ∧
    ∃ i, b i = 1 ∧ (∀ k, 0 ≤ g i k) ∧ ∀ k, h i k = 0

def reformulatedFeasible (b : D → ℝ) (g : ∀ i, M i → ℝ) (h : ∀ i, L i → ℝ)
    (α β : ℝ) (ξ : ∀ i, M i → ℝ) (η : ∀ i, L i → ℝ) : Prop :=
  (∀ i, b i * (1 - b i) = 0) ∧
    (α ≤ ∑ i, b i ∧ (∑ i, b i) ≤ β) ∧
    (∀ i k, 0 ≤ g i k + (1 - b i) * ξ i k) ∧
    ∀ i k, h i k + (1 - b i) * η i k = 0

/-- Projection/lifting equivalence of `prob:GDP` and `prob:GDP_ref`.
An explicit lift is `ξ = -g` and `η = -h`. -/
theorem feasible_iff_exists_slacks (b : D → ℝ) (g : ∀ i, M i → ℝ) (h : ∀ i, L i → ℝ)
    {α β : ℝ} (hα : 0 < α ∧ α < 1) (hβ : 1 < β ∧ β < 2) :
    feasible b g h ↔ ∃ ξ η, reformulatedFeasible b g h α β ξ η := by
  constructor
  · rintro ⟨hb, hs, i, hi, hg, hh⟩
    have hu := unique_selector b hb hs
    refine ⟨(fun i k => -g i k), (fun i k => -h i k),
      (fun i => (binary_equation_iff _).mpr (hb i)), ?_, ?_, ?_⟩
    · rw [hs]
      exact ⟨hα.2.le, hβ.1.le⟩
    · intro j k
      rcases hb j with hj | hj
      · simp [hj]
      · have hji : j = i := hu.unique hj hi
        subst j
        simpa [hi] using hg k
    · intro j k
      rcases hb j with hj | hj
      · simp [hj]
      · have hji : j = i := hu.unique hj hi
        subst j
        simpa [hi] using hh k
  · rintro ⟨ξ, η, hb, hs, hg, hh⟩
    have hb' : Binary b := fun i => (binary_equation_iff _).mp (hb i)
    have hs' := selector_sum_eq_one b hb' hα hβ hs
    obtain ⟨i, hi, _⟩ := unique_selector b hb' hs'
    refine ⟨hb', hs', i, hi, (fun k => ?_), (fun k => ?_)⟩
    · simpa [hi] using hg i k
    · simpa [hi] using hh i k

/-- The two relaxed selector bounds are strictly inactive at every feasible point. -/
theorem selector_bounds_inactive (b : D → ℝ) (g : ∀ i, M i → ℝ) (h : ∀ i, L i → ℝ)
    {α β : ℝ} (hα : 0 < α ∧ α < 1) (hβ : 1 < β ∧ β < 2)
    {ξ η} (hx : reformulatedFeasible b g h α β ξ η) :
    α < ∑ i, b i ∧ (∑ i, b i) < β := by
  have hb : Binary b := fun i => (binary_equation_iff _).mp (hx.1 i)
  rw [selector_sum_eq_one b hb hα hβ hx.2.1]
  exact ⟨hα.2, hβ.1⟩

end ContinuousReformulation.GDP
