import ContinuousReformulation.KKTTheorem
import ContinuousReformulation.TangentTools
import Mathlib.Order.Filter.AtTopBot.Finite

/-! # The tangent cone of the paper

The paper defines the tangent cones `T(x̂)` (proof of `theorem:ACQ`) and
`T_C(x̂)` (`definition:C-CQ`) by sequences: `d` is tangent to `S` at `x` if there
are `xˡ ∈ S` and `uˡ ↘ 0` with `xˡ → x` and `(xˡ - x) / uˡ → d`.
The formalization uses mathlib's `posTangentConeAt`. This file proves that
both cones coincide at points of `S`, both for the paper's definition with
strictly decreasing positive `uˡ` (`paperTangentCone`) and for the weaker variant
with positive `uˡ → 0` only (`seqTangentCone`); any definition in between (e.g.
with nonincreasing `uˡ`) therefore gives the same cone as well.
Consequently C-ACQ and ACQ, stated with the paper's cones, are exactly
`Problem.CACQ` and `Problem.ACQ` (`cacq_iff_paper`, `acq_iff_paper`).
-/

noncomputable section
open Set Filter
open scoped Topology BigOperators
set_option linter.unusedSectionVars false

namespace ContinuousReformulation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The tangent cone as defined in the paper, with `uˡ ↘ 0` strictly decreasing. -/
def paperTangentCone (S : Set E) (x : E) : Set E :=
  {d | ∃ (v : ℕ → E) (u : ℕ → ℝ), (∀ n, v n ∈ S) ∧ Tendsto v atTop (𝓝 x) ∧
    (∀ n, 0 < u n) ∧ StrictAnti u ∧ Tendsto u atTop (𝓝 0) ∧
    Tendsto (fun n => (u n)⁻¹ • (v n - x)) atTop (𝓝 d)}

/-- The variant without monotonicity of `uˡ`. -/
def seqTangentCone (S : Set E) (x : E) : Set E :=
  {d | ∃ (v : ℕ → E) (u : ℕ → ℝ), (∀ n, v n ∈ S) ∧ Tendsto v atTop (𝓝 x) ∧
    (∀ n, 0 < u n) ∧ Tendsto u atTop (𝓝 0) ∧
    Tendsto (fun n => (u n)⁻¹ • (v n - x)) atTop (𝓝 d)}

theorem paperTangentCone_subset_seq (S : Set E) (x : E) :
    paperTangentCone S x ⊆ seqTangentCone S x := by
  rintro d ⟨v, u, hv, hvx, hu, -, hu0, hd⟩
  exact ⟨v, u, hv, hvx, hu, hu0, hd⟩

theorem seqTangentCone_subset_pos (S : Set E) (x : E) :
    seqTangentCone S x ⊆ posTangentConeAt S x := by
  rintro d ⟨v, u, hv, hvx, hu, -, hd⟩
  apply mem_tangentConeAt_iff_exists_seq.mpr
  refine ⟨fun n => (⟨(u n)⁻¹, (inv_pos.mpr (hu n)).le⟩ : NNReal), fun n => v n - x,
    ?_, .of_forall fun n => by simpa using hv n, ?_⟩
  · simpa using hvx.sub_const x
  · exact hd

theorem pos_subset_paperTangentCone {S : Set E} {x : E} (hx : x ∈ S) :
    posTangentConeAt S x ⊆ paperTangentCone S x := by
  intro d hd
  obtain ⟨c, w, hcpos, hc, hw, hmem, hcw⟩ := positive_tangent_sequence hx hd
  obtain ⟨N, hN⟩ := eventually_atTop.mp hmem
  -- shift so that every term is feasible
  let c' : ℕ → ℝ := fun n => c (n + N)
  let w' : ℕ → E := fun n => w (n + N)
  have hc' : Tendsto c' atTop atTop := hc.comp (tendsto_add_atTop_nat N)
  -- a subsequence along which the scalars strictly increase
  obtain ⟨φ, hφ, hcφ⟩ := strictMono_subseq_of_tendsto_atTop hc'
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  refine ⟨fun n => x + w' (φ n), fun n => (c' (φ n))⁻¹, fun n => hN _ (by omega),
    ?_, fun n => inv_pos.mpr (hcpos _), ?_, ?_, ?_⟩
  · have h := (hw.comp (tendsto_add_atTop_nat N)).comp hφt
    simpa using tendsto_const_nhds (x := x) |>.add h
  · intro m n hmn
    exact inv_strictAnti₀ (hcpos _) (hcφ hmn)
  · exact tendsto_inv_atTop_zero.comp (hc'.comp hφt)
  · have h := (hcw.comp (tendsto_add_atTop_nat N)).comp hφt
    refine h.congr fun n => ?_
    simp [c', w']

/-- At a point of `S`, the paper's tangent cone is mathlib's positive tangent cone. -/
theorem posTangentConeAt_eq_paper {S : Set E} {x : E} (hx : x ∈ S) :
    posTangentConeAt S x = paperTangentCone S x :=
  Subset.antisymm (pos_subset_paperTangentCone hx)
    ((paperTangentCone_subset_seq S x).trans (seqTangentCone_subset_pos S x))

/-- At a point of `S`, the variant without monotonicity gives the same cone. -/
theorem posTangentConeAt_eq_seq {S : Set E} {x : E} (hx : x ∈ S) :
    posTangentConeAt S x = seqTangentCone S x :=
  Subset.antisymm ((pos_subset_paperTangentCone hx).trans (paperTangentCone_subset_seq S x))
    (seqTangentCone_subset_pos S x)

namespace Problem
variable {C B I J : Type*} [Fintype C] [Fintype B] [Fintype I] [Fintype J]
variable (P : Problem C B I J)

/-- C-ACQ exactly as in `definition:C-CQ`: `T_C(x̂) = L_C(x̂)` with the paper's `T_C`. -/
theorem cacq_iff_paper {x : Space C B} (hx : x ∈ P.feasible) :
    P.CACQ x ↔ paperTangentCone (P.fiber x.2) x.1 = P.continuousLinearizedCone x := by
  rw [CACQ, posTangentConeAt_eq_paper (show x.1 ∈ P.fiber x.2 from hx)]

/-- ACQ of `prob:MBNLP_ref` exactly as in the proof of `theorem:ACQ`: `T(x̂) = L(x̂)`. -/
theorem acq_iff_paper {x : Space C B} (hx : x ∈ P.feasible) :
    P.ACQ x ↔ paperTangentCone P.reformulatedFeasible x = P.linearizedCone x := by
  rw [ACQ, posTangentConeAt_eq_paper (P.feasible_eq_reformulated ▸ hx)]

end Problem

/-- ACQ of a smooth NLP with the paper's tangent cone. -/
theorem NLP.acq_iff_paper {I J : Type*} [Fintype I] [Fintype J] (N : NLP E I J) {x : E}
    (hx : x ∈ N.feasible) :
    N.ACQ x ↔ paperTangentCone N.feasible x = N.linearizedCone x := by
  rw [NLP.ACQ, posTangentConeAt_eq_paper hx]

end ContinuousReformulation
