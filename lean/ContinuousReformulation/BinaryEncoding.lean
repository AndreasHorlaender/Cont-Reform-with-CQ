import ContinuousReformulation.BinaryOnly
import Mathlib.Data.Nat.Size

/-! # Binary expansion for bounded integer variables

This verifies the encoding mentioned after Theorem `theorem:KKT`.
The CQ theorems make no assumptions about how functions depend on binary variables.

An integer `z ∈ [lower, upper]` is replaced by `lower + ∑ 2^i b_i` with `k` bits,
`2^k > upper - lower`. Unless `upper - lower + 1 = 2^k`, binary vectors then also
encode integers above `upper` (`exists_encoding_above_upper`), so the bound
`lower + ∑ 2^i b_i ≤ upper` must be kept (`integer_interval_iff_encoding`). This bound
depends only on the binary variables, so by `remark:binary_only` it violates
C-LICQ and C-MFCQ where it is active (`not_clicq_cmfcq_of_constant_fiber`). Its
relaxation with a margin `θ ∈ (0, 1)` keeps exactly the same binary vectors
(`relaxed_bound_iff`) and is inactive at all of them (`relaxed_bound_inactive`).
-/

noncomputable section
open scoped BigOperators
namespace ContinuousReformulation

theorem binary_expansion_is_integer (k : ℕ) (b : Fin k → ℝ) (hb : Binary b) :
    ∃ z : ℤ, (z : ℝ) = ∑ i, (2 : ℝ) ^ i.val * b i := by
  classical
  refine ⟨∑ i : Fin k, if b i = 1 then (2 : ℤ) ^ i.val else 0, ?_⟩
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rcases hb i with hi | hi <;> simp [hi]

theorem bounded_nat_binary_encoding (k n : ℕ) (hn : n < 2 ^ k) :
    ∃ b : Fin k → ℝ, Binary b ∧ (n : ℝ) = ∑ i, (2 : ℝ) ^ i.val * b i := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by simpa using hn
    refine ⟨Fin.elim0, (fun i => Fin.elim0 i), ?_⟩
    simp [hn0]
  | succ k ih =>
    have hq : n / 2 < 2 ^ k := by
      rw [pow_succ] at hn
      omega
    obtain ⟨b, hb, hs⟩ := ih (n / 2) hq
    let d : ℝ := (n % 2 : ℕ)
    have hd : d = 0 ∨ d = 1 := by
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [d, h]
    refine ⟨Fin.cons d b, (fun i => Fin.cases hd (fun j => hb j) i), ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero,
      one_mul, pow_succ]
    have he : (∑ i : Fin k, (2 : ℝ) ^ i.val * 2 * b i) =
        2 * ∑ i : Fin k, (2 : ℝ) ^ i.val * b i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he, ← hs]
    dsimp [d]
    exact_mod_cast (Nat.mod_add_div n 2).symm

/-- A lower-bound shift handles signed integer variables as well. -/
theorem bounded_int_binary_encoding (lower z : ℤ) (k : ℕ)
    (hl : lower ≤ z) (hu : z - lower < (2 : ℤ) ^ k) :
    ∃ b : Fin k → ℝ, Binary b ∧ (z : ℝ) = (lower : ℝ) + ∑ i, (2 : ℝ) ^ i.val * b i := by
  let n := (z - lower).toNat
  have hn : (n : ℤ) = z - lower := Int.toNat_of_nonneg (sub_nonneg.mpr hl)
  have hbound : n < 2 ^ k := by
    have he : (n : ℤ) < (2 : ℤ) ^ k := hn ▸ hu
    exact_mod_cast he
  obtain ⟨b, hb, he⟩ := bounded_nat_binary_encoding k n hbound
  refine ⟨b, hb, ?_⟩
  rw [← he]
  have hnreal : (n : ℝ) = (z : ℝ) - (lower : ℝ) := by exact_mod_cast hn
  linarith

/-- A single finite bit width, the binary length of `upper - lower`, represents an
entire bounded integer interval. -/
theorem integer_interval_binary_encoding (lower upper : ℤ) (hlu : lower ≤ upper) :
    ∃ k : ℕ, ∀ z : ℤ, lower ≤ z → z ≤ upper →
      ∃ b : Fin k → ℝ, Binary b ∧
        (z : ℝ) = (lower : ℝ) + ∑ i, (2 : ℝ) ^ i.val * b i := by
  let n := (upper - lower).toNat
  let k := Nat.size n
  have hn : (n : ℤ) = upper - lower := Int.toNat_of_nonneg (sub_nonneg.mpr hlu)
  have hpow : upper - lower < (2 : ℤ) ^ k := by
    rw [← hn]
    exact_mod_cast Nat.lt_size_self n
  refine ⟨k, fun z hl hu => bounded_int_binary_encoding lower z k hl ?_⟩
  exact lt_of_le_of_lt (sub_le_sub_right hu lower) hpow

/-- The value of a binary expansion with `k` bits lies in `[0, 2^k - 1]`. -/
theorem binary_expansion_bounds (k : ℕ) (b : Fin k → ℝ) (hb : Binary b) :
    0 ≤ ∑ i, (2 : ℝ) ^ i.val * b i ∧ ∑ i, (2 : ℝ) ^ i.val * b i ≤ 2 ^ k - 1 := by
  have hgeom : ∑ i : Fin k, (2 : ℝ) ^ i.val = 2 ^ k - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (2 : ℝ) ^ i), geom_sum_eq (by norm_num)]
    norm_num
  constructor
  · apply Finset.sum_nonneg
    intro i _
    rcases hb i with h | h <;> simp [h]
  · rw [← hgeom]
    apply Finset.sum_le_sum
    intro i _
    rcases hb i with h | h <;> simp [h]

/-- Without the bound constraint, the binary expansion overshoots `upper`
whenever `upper - lower + 1 < 2^k`: all bits equal to one encode an integer
above `upper`. -/
theorem exists_encoding_above_upper (lower upper : ℤ) (k : ℕ)
    (hk : upper - lower + 1 < (2 : ℤ) ^ k) :
    ∃ b : Fin k → ℝ, Binary b ∧ (upper : ℝ) < lower + ∑ i, (2 : ℝ) ^ i.val * b i := by
  refine ⟨fun _ => 1, fun _ => Or.inr rfl, ?_⟩
  have hgeom : ∑ i : Fin k, (2 : ℝ) ^ i.val * 1 = 2 ^ k - 1 := by
    simp only [mul_one]
    rw [Fin.sum_univ_eq_sum_range (fun i => (2 : ℝ) ^ i), geom_sum_eq (by norm_num)]
    norm_num
  rw [hgeom]
  have hk' : ((upper - lower + 1 : ℤ) : ℝ) < ((2 : ℤ) ^ k : ℤ) := by exact_mod_cast hk
  push_cast at hk'
  linarith

/-- With the bound constraint `lower + ∑ 2^i b_i ≤ upper`, binary expansions
encode exactly the integers of `[lower, upper]`. -/
theorem integer_interval_iff_encoding (lower upper : ℤ) (k : ℕ)
    (hk : upper - lower < (2 : ℤ) ^ k) (z : ℤ) :
    (lower ≤ z ∧ z ≤ upper) ↔
      ∃ b : Fin k → ℝ, Binary b ∧
        (z : ℝ) = lower + ∑ i, (2 : ℝ) ^ i.val * b i ∧
        (lower : ℝ) + ∑ i, (2 : ℝ) ^ i.val * b i ≤ upper := by
  constructor
  · rintro ⟨hl, hu⟩
    obtain ⟨b, hb, he⟩ := bounded_int_binary_encoding lower z k hl (by omega)
    refine ⟨b, hb, he, ?_⟩
    rw [← he]
    exact_mod_cast hu
  · rintro ⟨b, hb, he, hu⟩
    have h0 := (binary_expansion_bounds k b hb).1
    have hl : (lower : ℝ) ≤ z := by rw [he]; linarith
    have hu' : (z : ℝ) ≤ upper := by rw [he]; exact hu
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hu'⟩

/-- The bound constraint `upper - lower - ∑ 2^i b_i ≥ 0`, relaxed by `θ ∈ (0, 1)`
as in `remark:binary_only`, admits exactly the same binary vectors. -/
theorem relaxed_bound_iff (lower upper : ℤ) (k : ℕ) (b : Fin k → ℝ) (hb : Binary b)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    0 ≤ (upper : ℝ) - lower - ∑ i, (2 : ℝ) ^ i.val * b i ↔
      -θ ≤ (upper : ℝ) - lower - ∑ i, (2 : ℝ) ^ i.val * b i := by
  obtain ⟨m, hm⟩ := binary_expansion_is_integer k b hb
  apply relaxed_inequality_iff hθ
  intro hneg
  rw [← hm] at hneg ⊢
  have hint : ((upper - lower - m : ℤ) : ℝ) < 0 := by push_cast; exact hneg
  have hle : upper - lower - m ≤ -1 := by
    have : upper - lower - m < 0 := by exact_mod_cast hint
    omega
  have hle' : ((upper - lower - m : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hle
  push_cast at hle'
  rw [abs_of_neg hneg]
  linarith

/-- The relaxed bound constraint `upper - lower - ∑ 2^i b_i + θ ≥ 0` is inactive at
every binary vector satisfying it, so it affects neither C-LICQ nor C-MFCQ. -/
theorem relaxed_bound_inactive (lower upper : ℤ) (k : ℕ) (b : Fin k → ℝ) (hb : Binary b)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (hfeas : -θ ≤ (upper : ℝ) - lower - ∑ i, (2 : ℝ) ^ i.val * b i) :
    0 < (upper : ℝ) - lower - ∑ i, (2 : ℝ) ^ i.val * b i + θ :=
  relaxed_inequality_inactive hθ ((relaxed_bound_iff lower upper k b hb hθ hθ1).mpr hfeas)

end ContinuousReformulation
