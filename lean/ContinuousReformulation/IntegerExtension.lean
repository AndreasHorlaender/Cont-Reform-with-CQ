import ContinuousReformulation.Subproblems
import ContinuousReformulation.BinaryEncoding
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The KKT theorem for bounded mixed-integer problems

Source: the last sentences of the remark after `theorem:KKT`: the results
generalize to bounded integer variables by replacing each integer variable by its
binary expansion, and the proofs of the CQ theorems remain valid because they do
not use how the constraints depend on the binary variables.

An integer variable `x_j ∈ {lower_j, …, upper_j}` is replaced by
`lower_j + ∑_{k < K_j} 2^k b_{j,k}` with `2^{K_j} > upper_j - lower_j`.
The encoded MBNLP (`encoded`) consists of the original constraints composed with
this affine substitution and of the bound constraints
`upper_j - lower_j - ∑_k 2^k b_{j,k} ≥ 0`, relaxed by `θ ∈ (0, 1)` as in
`remark:binary_only`. (The bounds are needed unless `upper_j - lower_j + 1` is a
power of two, see `exists_encoding_above_upper`; relaxed, they are never active.)

`IntProblem.kkt` is the resulting KKT theorem: a local minimizer of the
mixed-integer problem at which the continuous subproblem satisfies ACQ, MFCQ, or
LICQ (i.e. C-ACQ, C-MFCQ, or C-LICQ) satisfies `eq:KKT_final`. Its proof applies
`Problem.kkt` (hence Theorems 3.1–3.3) to the encoded MBNLP.
-/

noncomputable section
open Set Filter
open scoped Topology BigOperators
set_option linter.unusedSectionVars false

namespace ContinuousReformulation

/-- A mixed-integer problem whose variables `x_Z` are integers in `[lower, upper]`. -/
structure IntProblem (C Z I J : Type*) extends Problem C Z I J where
  lower : Z → ℤ
  upper : Z → ℤ

namespace IntProblem
variable {C Z I J : Type*} [Fintype C] [Fintype Z] [Fintype I] [Fintype J]
variable (Q : IntProblem C Z I J)

def feasible : Set (Space C Z) :=
  {x | (∀ i, 0 ≤ Q.inequality i x) ∧ (∀ j, Q.equality j x = 0) ∧
    ∀ j, ∃ n : ℤ, x.2 j = n ∧ Q.lower j ≤ n ∧ n ≤ Q.upper j}

/-- The conditions `eq:KKT_final` for the mixed-integer problem. -/
def KKT (x : Space C Z) (lam : I → ℝ) (μ : J → ℝ) : Prop :=
  x ∈ Q.feasible ∧ (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i * Q.inequality i x) = 0 ∧
    Q.toProblem.cdf x = (∑ i, lam i • Q.toProblem.cdg x i) + ∑ j, μ j • Q.toProblem.cdh x j

/-! ### The binary expansion -/

variable (K : Z → ℕ)

/-- The binary variables `b_{j,k}`, `k < K_j`. -/
abbrev Bits (K : Z → ℕ) := Σ j, Fin (K j)

/-- `b ↦ (∑_k 2^k b_{j,k})_j`. -/
def bitValueL : (Bits K → ℝ) →L[ℝ] (Z → ℝ) :=
  ContinuousLinearMap.pi fun j => ∑ k : Fin (K j),
    ((2 : ℝ) ^ k.val) • (ContinuousLinearMap.proj (⟨j, k⟩ : Bits K) : (Bits K → ℝ) →L[ℝ] ℝ)

theorem bitValueL_apply (b : Bits K → ℝ) (j : Z) :
    bitValueL K b j = ∑ k : Fin (K j), (2 : ℝ) ^ k.val * b ⟨j, k⟩ := by
  simp [bitValueL]

/-- The decoded integer variables `lower_j + ∑_k 2^k b_{j,k}`. -/
def decode (b : Bits K → ℝ) : Z → ℝ := (fun j => (Q.lower j : ℝ)) + bitValueL K b

theorem decode_apply (b : Bits K → ℝ) (j : Z) :
    Q.decode K b j = Q.lower j + ∑ k : Fin (K j), (2 : ℝ) ^ k.val * b ⟨j, k⟩ := by
  simp only [decode, Pi.add_apply, bitValueL_apply]

/-- The substitution `(x_C, b) ↦ (x_C, decode b)`. -/
def embed (y : Space C (Bits K)) : Space C Z := (y.1, Q.decode K y.2)

def embedL : Space C (Bits K) →L[ℝ] Space C Z :=
  (ContinuousLinearMap.fst ℝ (C → ℝ) (Bits K → ℝ)).prod
    ((bitValueL K).comp (ContinuousLinearMap.snd ℝ (C → ℝ) (Bits K → ℝ)))

theorem hasFDerivAt_embed (y : Space C (Bits K)) :
    HasFDerivAt (Q.embed K) (embedL K) y :=
  (ContinuousLinearMap.fst ℝ (C → ℝ) (Bits K → ℝ)).hasFDerivAt.prodMk
    (((bitValueL K).comp (ContinuousLinearMap.snd ℝ (C → ℝ) (Bits K → ℝ))).hasFDerivAt.const_add
      (fun j => (Q.lower j : ℝ)))

theorem contDiff_embed : ContDiff ℝ 1 (Q.embed K) :=
  contDiff_fst.prodMk (contDiff_const.add
    ((bitValueL K).contDiff.comp contDiff_snd))

theorem embedL_inl :
    (embedL K).comp (ContinuousLinearMap.inl ℝ (C → ℝ) (Bits K → ℝ)) =
      ContinuousLinearMap.inl ℝ (C → ℝ) (Z → ℝ) := by
  apply ContinuousLinearMap.ext
  intro d
  simp [embedL]

/-- Continuous partial derivatives are unchanged by the substitution. -/
theorem fderiv_comp_embed_inl {φ : Space C Z → ℝ} {y : Space C (Bits K)}
    (hφ : DifferentiableAt ℝ φ (Q.embed K y)) :
    (fderiv ℝ (fun y' => φ (Q.embed K y')) y).comp
        (ContinuousLinearMap.inl ℝ (C → ℝ) (Bits K → ℝ)) =
      (fderiv ℝ φ (Q.embed K y)).comp (ContinuousLinearMap.inl ℝ (C → ℝ) (Z → ℝ)) := by
  have h : HasFDerivAt (fun y' => φ (Q.embed K y'))
      ((fderiv ℝ φ (Q.embed K y)).comp (embedL K)) y :=
    hφ.hasFDerivAt.comp y (Q.hasFDerivAt_embed K y)
  rw [h.fderiv, ContinuousLinearMap.comp_assoc, embedL_inl]

theorem binary_slice {b : Bits K → ℝ} (hb : Binary b) (j : Z) :
    Binary (fun k : Fin (K j) => b ⟨j, k⟩) := fun _ => hb _

/-- Every integer point in the bounds has a binary encoding. -/
theorem exists_encoding (hK : ∀ j, Q.upper j - Q.lower j < 2 ^ K j) {z : Z → ℝ}
    (hz : ∀ j, ∃ n : ℤ, z j = n ∧ Q.lower j ≤ n ∧ n ≤ Q.upper j) :
    ∃ b : Bits K → ℝ, Binary b ∧ Q.decode K b = z := by
  have h : ∀ j, ∃ bj : Fin (K j) → ℝ, Binary bj ∧
      z j = Q.lower j + ∑ k, (2 : ℝ) ^ k.val * bj k := by
    intro j
    obtain ⟨n, hn, hl, hu⟩ := hz j
    obtain ⟨bj, hbj, he⟩ := bounded_int_binary_encoding (Q.lower j) n (K j) hl
      (by linarith [hK j])
    exact ⟨bj, hbj, by rw [hn, he]⟩
  choose bj hbj he using h
  refine ⟨fun p => bj p.1 p.2, fun p => hbj p.1 p.2, ?_⟩
  funext j
  rw [decode_apply, he j]

/-! ### The encoded MBNLP -/

/-- The relaxed bound `upper_j - lower_j - ∑_k 2^k b_{j,k} + θ ≥ 0`. -/
def bound (θ : ℝ) (j : Z) (y : Space C (Bits K)) : ℝ :=
  (Q.upper j : ℝ) - Q.lower j - bitValueL K y.2 j + θ

theorem bound_apply (θ : ℝ) (j : Z) (y : Space C (Bits K)) :
    Q.bound K θ j y =
      (Q.upper j : ℝ) - Q.lower j - ∑ k : Fin (K j), (2 : ℝ) ^ k.val * y.2 ⟨j, k⟩ + θ := by
  rw [bound, bitValueL_apply]

theorem contDiff_bound (θ : ℝ) (j : Z) : ContDiff ℝ 1 (Q.bound K θ j) :=
  (contDiff_const.sub (((ContinuousLinearMap.proj j : (Z → ℝ) →L[ℝ] ℝ).comp
    ((bitValueL K).comp (ContinuousLinearMap.snd ℝ (C → ℝ) (Bits K → ℝ)))).contDiff)).add
    contDiff_const

/-- The original data composed with the substitution. -/
def base : Problem C (Bits K) I J where
  objective y := Q.objective (Q.embed K y)
  inequality i y := Q.inequality i (Q.embed K y)
  equality j y := Q.equality j (Q.embed K y)

/-- The MBNLP obtained by binary expansion, with the relaxed bounds. -/
def encoded (θ : ℝ) : Problem C (Bits K) (I ⊕ Z) J :=
  (Q.base K).addInequalities (Q.bound K θ)

variable {K} {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
include hθ hθ1

/-- The encoded MBNLP has exactly the encodings of the mixed-integer feasible points. -/
theorem encoded_feasible_iff (c : C → ℝ) (b : Bits K → ℝ) :
    (c, b) ∈ (Q.encoded K θ).feasible ↔ Binary b ∧ (c, Q.decode K b) ∈ Q.feasible := by
  constructor
  · rintro ⟨hg, hh, hb⟩
    refine ⟨hb, fun i => hg (Sum.inl i), hh, fun j => ?_⟩
    have hbnd : -θ ≤ (Q.upper j : ℝ) - Q.lower j -
        ∑ k : Fin (K j), (2 : ℝ) ^ k.val * b ⟨j, k⟩ := by
      have h := hg (Sum.inr j)
      change 0 ≤ Q.bound K θ j (c, b) at h
      rw [bound_apply] at h
      linarith
    have hup := (relaxed_bound_iff (Q.lower j) (Q.upper j) (K j) _
      (binary_slice K hb j) hθ hθ1).mpr hbnd
    obtain ⟨m, hm⟩ := binary_expansion_is_integer (K j) _ (binary_slice K hb j)
    have h0 := (binary_expansion_bounds (K j) _ (binary_slice K hb j)).1
    rw [← hm] at hup h0
    have hm0 : 0 ≤ m := by exact_mod_cast h0
    have hmu : (m : ℝ) ≤ Q.upper j - Q.lower j := by linarith
    have hmu' : m ≤ Q.upper j - Q.lower j := by exact_mod_cast hmu
    refine ⟨Q.lower j + m, ?_, by omega, by omega⟩
    change Q.decode K b j = _
    rw [decode_apply, ← hm]
    push_cast
    ring
  · rintro ⟨hb, hg, hh, hz⟩
    refine ⟨?_, hh, hb⟩
    rintro (i | j)
    · exact hg i
    · obtain ⟨n, hn, -, hu⟩ := hz j
      change 0 ≤ Q.bound K θ j (c, b)
      rw [bound_apply]
      have he : Q.decode K b j = n := hn
      rw [decode_apply] at he
      have hu' : (n : ℝ) ≤ Q.upper j := by exact_mod_cast hu
      linarith

/-- The relaxed bounds are inactive at every feasible point of the encoded MBNLP. -/
theorem bound_pos {y : Space C (Bits K)} (hy : y ∈ (Q.encoded K θ).feasible) (j : Z) :
    0 < Q.bound K θ j y := by
  have h := hy.1 (Sum.inr j)
  change 0 ≤ Q.bound K θ j y at h
  rw [bound_apply] at h ⊢
  exact relaxed_bound_inactive _ _ _ _ (binary_slice K hy.2.2 j) hθ hθ1 (by linarith)

/-- A local minimizer of the mixed-integer problem gives a local minimizer of the
encoded MBNLP at every encoding. -/
theorem localMin_encoded {c : C → ℝ} {b : Bits K → ℝ}
    (hy : (c, b) ∈ (Q.encoded K θ).feasible)
    (hm : IsLocalMinOn Q.objective Q.feasible (c, Q.decode K b)) :
    IsLocalMinOn (Q.encoded K θ).objective (Q.encoded K θ).feasible (c, b) := by
  have hmaps : MapsTo (Q.embed K) (Q.encoded K θ).feasible Q.feasible := by
    rintro ⟨c', b'⟩ h
    exact ((Q.encoded_feasible_iff hθ hθ1 c' b').mp h).2
  exact IsLocalMinOn.comp_continuousOn (g := Q.embed K) (b := (c, b)) hm hmaps
    (Q.contDiff_embed K).continuous.continuousOn hy

omit hθ hθ1 in
/-- **`theorem:KKT` for bounded mixed-integer problems.** -/
theorem kkt (K : Z → ℕ) (hK : ∀ j, Q.upper j - Q.lower j < 2 ^ K j)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    {x : Space C Z} (hx : x ∈ Q.feasible) (hm : IsLocalMinOn Q.objective Q.feasible x)
    (hf : ContDiff ℝ 1 Q.objective)
    (hg : ∀ i, ContDiff ℝ 1 (Q.inequality i))
    (hh : ∀ j, ContDiff ℝ 1 (Q.equality j))
    (hcq : (Q.subproblem x.2).ACQ x.1 ∨ (Q.subproblem x.2).MFCQ x.1 ∨
      (Q.subproblem x.2).LICQ x.1) :
    ∃ (lam : I → ℝ) (μ : J → ℝ), Q.KKT x lam μ := by
  obtain ⟨c, z⟩ := x
  obtain ⟨b, hb, hdec⟩ := Q.exists_encoding K hK hx.2.2
  subst hdec
  have hy : (c, b) ∈ (Q.encoded K θ).feasible :=
    (Q.encoded_feasible_iff hθ hθ1 c b).mpr ⟨hb, hx⟩
  have hm' := Q.localMin_encoded hθ hθ1 hy hm
  have hE := Q.contDiff_embed K
  have hbf : ContDiff ℝ 1 (Q.base K).objective := hf.comp hE
  have hbg (i : I) : ContDiff ℝ 1 ((Q.base K).inequality i) := (hg i).comp hE
  have hbh (j : J) : ContDiff ℝ 1 ((Q.base K).equality j) := (hh j).comp hE
  have hdg (i : I) : DifferentiableAt ℝ ((Q.base K).inequality i) (c, b) :=
    (hbg i).differentiable one_ne_zero _
  have hdh (j : J) : DifferentiableAt ℝ ((Q.base K).equality j) (c, b) :=
    (hbh j).differentiable one_ne_zero _
  have hpos : ∀ j, 0 < Q.bound K θ j (c, b) := Q.bound_pos hθ hθ1 hy
  -- the C-CQ of the encoded MBNLP
  have hcq' : (Q.encoded K θ).CACQ (c, b) ∨ (Q.encoded K θ).CMFCQ (c, b) ∨
      (Q.encoded K θ).CLICQ (c, b) := by
    rcases hcq with h | h | h
    · have h1 : (Q.base K).CACQ (c, b) := (Problem.subproblem_acq_iff hdg hdh hb).mp h
      exact Or.inl (((Q.base K).cacq_addInequalities_iff (Q.bound K θ) hy
        (fun _ _ => rfl) (fun j => (Q.contDiff_bound K θ j).differentiable one_ne_zero _)).mpr h1)
    · have h1 : (Q.base K).CMFCQ (c, b) := (Problem.subproblem_mfcq_iff hdg hdh).mp h
      exact Or.inr (Or.inl (((Q.base K).cmfcq_addInequalities_iff (Q.bound K θ) hpos).mpr h1))
    · have h1 : (Q.base K).CLICQ (c, b) := (Problem.subproblem_licq_iff hdg hdh).mp h
      exact Or.inr (Or.inr (((Q.base K).clicq_addInequalities_iff (Q.bound K θ) hpos).mpr h1))
  -- Theorem 4.1 for the encoded MBNLP
  obtain ⟨lam', μ, -, hdual, hcomp, hstat⟩ := (Q.encoded K θ).kkt hy hm' hbf
    (fun r => by
      cases r with
      | inl i => exact hbg i
      | inr j => exact Q.contDiff_bound K θ j)
    hbh hcq'
  -- the multipliers of the inactive bounds vanish
  have hterms := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ =>
    mul_nonneg (hdual r) (hy.1 r))).mp hcomp
  have hzero (j : Z) : lam' (Sum.inr j) = 0 := by
    have h := hterms (Sum.inr j) (Finset.mem_univ _)
    exact (mul_eq_zero.mp h).resolve_right (hpos j).ne'
  have hcomp' : ∑ i, lam' (Sum.inl i) * Q.inequality i (c, Q.decode K b) = 0 :=
    Finset.sum_eq_zero fun i _ => hterms (Sum.inl i) (Finset.mem_univ _)
  -- continuous partial derivatives are those of the mixed-integer problem
  have hcdf : (Q.encoded K θ).cdf (c, b) = Q.toProblem.cdf (c, Q.decode K b) :=
    Q.fderiv_comp_embed_inl K (hf.differentiable one_ne_zero _)
  have hcdg (i : I) : (Q.encoded K θ).cdg (c, b) (Sum.inl i) =
      Q.toProblem.cdg (c, Q.decode K b) i :=
    Q.fderiv_comp_embed_inl K ((hg i).differentiable one_ne_zero _)
  have hcdh (j : J) : (Q.encoded K θ).cdh (c, b) j = Q.toProblem.cdh (c, Q.decode K b) j :=
    Q.fderiv_comp_embed_inl K ((hh j).differentiable one_ne_zero _)
  rw [hcdf, Fintype.sum_sum_type] at hstat
  simp only [hzero, zero_smul, Finset.sum_const_zero, add_zero, hcdg, hcdh] at hstat
  exact ⟨fun i => lam' (Sum.inl i), μ, hx, fun i => hdual _, hcomp', hstat⟩

end IntProblem
end ContinuousReformulation
