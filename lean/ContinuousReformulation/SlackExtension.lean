import ContinuousReformulation.TangentTools
import ContinuousReformulation.ClassicalOptimality

/-! # Independent slack extensions preserve constraint qualifications

This is the general argument used in the last paragraph of `remark:GDP`:
at a fixed binary assignment, every nonselected inequality/equality has its
own free slack with coefficient one. Selected-disjunct constraints form the
base system. The results here allow arbitrary dependence on the base variables.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Set Filter
open scoped Topology BigOperators
namespace ContinuousReformulation.SlackExtension

variable {E I J A K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype I] [Fintype J] [Fintype A] [Fintype K]

/-- Rows independent in the original variables remain independent when unused
continuous variables (the selected disjunct's slacks) are added. -/
theorem unused_variables_licq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : A → StrongDual ℝ E) (hr : LinearIndependent ℝ r) :
    LinearIndependent ℝ (fun a => (r a).comp (ContinuousLinearMap.fst ℝ E F)) := by
  rw [Fintype.linearIndependent_iff] at hr ⊢
  intro a ha
  have he : ∑ i, a i • r i = 0 := by
    apply ContinuousLinearMap.ext
    intro d
    have h := congrArg (fun L : StrongDual ℝ (E × F) => L (d, 0)) ha
    simpa using h
  exact hr a he

theorem unused_variables_mfcq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : A → StrongDual ℝ E) (h : K → StrongDual ℝ E)
    (hh : LinearIndependent ℝ h) (hv : ∃ v, (∀ k, h k v = 0) ∧ ∀ a, 0 < g a v) :
    LinearIndependent ℝ (fun k => (h k).comp (ContinuousLinearMap.fst ℝ E F)) ∧
    ∃ d : E × F, (∀ k, h k d.1 = 0) ∧ ∀ a, 0 < g a d.1 := by
  obtain ⟨v, he, hg⟩ := hv
  exact ⟨unused_variables_licq h hh, (v, 0), he, hg⟩

theorem unused_variables_acq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S L : Set E} {x : E} (hx : x ∈ S) (y : F)
    (hACQ : posTangentConeAt S x = L) :
    posTangentConeAt (S ×ˢ (univ : Set F)) (x, y) = L ×ˢ (univ : Set F) := by
  rw [tangent_prod_univ_eq hx y, hACQ]

abbrev Space (E I J : Type*) := E × ((I → ℝ) × (J → ℝ))

def baseRow (r : StrongDual ℝ E) : StrongDual ℝ (Space E I J) :=
  r.comp (ContinuousLinearMap.fst ℝ E ((I → ℝ) × (J → ℝ)))

def inequalityRow (G' : E →L[ℝ] (I → ℝ)) (i : I) : StrongDual ℝ (Space E I J) :=
  baseRow ((ContinuousLinearMap.proj i).comp G') +
    ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (I → ℝ) (J → ℝ))).comp
      (ContinuousLinearMap.snd ℝ E ((I → ℝ) × (J → ℝ)))

def equalityRow (H' : E →L[ℝ] (J → ℝ)) (j : J) : StrongDual ℝ (Space E I J) :=
  baseRow ((ContinuousLinearMap.proj j).comp H') +
    ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ (I → ℝ) (J → ℝ))).comp
      (ContinuousLinearMap.snd ℝ E ((I → ℝ) × (J → ℝ)))

@[simp] theorem baseRow_apply (r : StrongDual ℝ E) (d : Space E I J) :
    baseRow r d = r d.1 := rfl
@[simp] theorem inequalityRow_apply (G' : E →L[ℝ] (I → ℝ)) (i : I) (d : Space E I J) :
    inequalityRow G' i d = G' d.1 i + d.2.1 i := rfl
@[simp] theorem equalityRow_apply (H' : E →L[ℝ] (J → ℝ)) (j : J) (d : Space E I J) :
    equalityRow H' j d = H' d.1 j + d.2.2 j := rfl

def rows (r : A → StrongDual ℝ E) (G' : E →L[ℝ] (I → ℝ))
    (H' : E →L[ℝ] (J → ℝ)) : A ⊕ (I ⊕ J) → StrongDual ℝ (Space E I J) :=
  Sum.elim (fun a => baseRow (r a)) (Sum.elim (inequalityRow G') (equalityRow H'))

/-- LICQ is preserved even if all nonselected inequalities are counted as active. -/
theorem licq_preserved (r : A → StrongDual ℝ E) (G' : E →L[ℝ] (I → ℝ))
    (H' : E →L[ℝ] (J → ℝ)) (hr : LinearIndependent ℝ r) :
    LinearIndependent ℝ (rows r G' H') := by
  classical
  rw [Fintype.linearIndependent_iff] at hr ⊢
  intro a ha
  have hg (i : I) : a (Sum.inr (Sum.inl i)) = 0 := by
    have he := congrArg (fun L : StrongDual ℝ (Space E I J) => L (0, (Pi.single i 1, 0))) ha
    simpa [rows, Fintype.sum_sum_type, Pi.single_apply, mul_ite, ite_mul] using he
  have hh (j : J) : a (Sum.inr (Sum.inr j)) = 0 := by
    have he := congrArg (fun L : StrongDual ℝ (Space E I J) => L (0, (0, Pi.single j 1))) ha
    simpa [rows, Fintype.sum_sum_type, Pi.single_apply, mul_ite, ite_mul] using he
  have hbase : ∑ k, a (Sum.inl k) • r k = 0 := by
    apply ContinuousLinearMap.ext
    intro d
    have he := congrArg (fun L : StrongDual ℝ (Space E I J) => L (d, (0, 0))) ha
    simpa [rows, Fintype.sum_sum_type, hg, hh] using he
  intro k
  cases k with
  | inl k => exact hr _ hbase k
  | inr k => cases k with
    | inl i => exact hg i
    | inr j => exact hh j

/-- MFCQ survives: nonselected inequality slacks can make every new row
strictly positive, while equality slacks cancel their base differentials. -/
theorem mfcq_preserved (g : A → StrongDual ℝ E) (h : K → StrongDual ℝ E)
    (G' : E →L[ℝ] (I → ℝ)) (H' : E →L[ℝ] (J → ℝ))
    (hh : LinearIndependent ℝ h)
    (hv : ∃ v, (∀ k, h k v = 0) ∧ ∀ a, 0 < g a v) :
    LinearIndependent ℝ (Sum.elim (fun k => (baseRow (I := I) (J := J) (h k)))
      (equalityRow H')) ∧
    ∃ d : Space E I J,
      (∀ k, (Sum.elim (fun k => baseRow (h k)) (equalityRow H')) k d = 0) ∧
      ∀ a, 0 < (Sum.elim (fun a => baseRow (g a)) (inequalityRow G')) a d := by
  have hr := licq_preserved h G' H' hh
  let e : K ⊕ J → K ⊕ (I ⊕ J) := Sum.map id Sum.inr
  have hei : Function.Injective e := by
    intro a b hab
    cases a <;> cases b <;> simp_all [e]
  have heq : LinearIndependent ℝ (Sum.elim (fun k => (baseRow (I := I) (J := J) (h k)))
      (equalityRow H')) := by
    convert hr.comp e hei using 1
    funext k
    cases k <;> rfl
  obtain ⟨v, hhv, hgv⟩ := hv
  refine ⟨heq, (v, ((fun i => 1 - G' v i), (fun j => -H' v j))), ?_, ?_⟩
  · intro k
    cases k with
    | inl k => exact hhv k
    | inr j => simp
  · intro a
    cases a with
    | inl a => exact hgv a
    | inr i => simp

def feasible (S : Set E) (G : E → I → ℝ) (H : E → J → ℝ) : Set (Space E I J) :=
  {p | p.1 ∈ S ∧ (∀ i, 0 ≤ G p.1 i + p.2.1 i) ∧ ∀ j, H p.1 j + p.2.2 j = 0}

def linearized (L : Set E) (G : E → I → ℝ) (_H : E → J → ℝ)
    (G' : E →L[ℝ] (I → ℝ)) (H' : E →L[ℝ] (J → ℝ)) (p : Space E I J) :
    Set (Space E I J) :=
  {d | d.1 ∈ L ∧ (∀ i, G p.1 i + p.2.1 i = 0 → 0 ≤ inequalityRow G' i d) ∧
    ∀ j, equalityRow H' j d = 0}

theorem hasFDerivAt_inequalityRow {G : E → I → ℝ} {G' : E →L[ℝ] (I → ℝ)}
    {p : Space E I J} (hG : HasFDerivAt G G' p.1) (i : I) :
    HasFDerivAt (fun z : Space E I J => G z.1 i + z.2.1 i) (inequalityRow G' i) p := by
  exact (((ContinuousLinearMap.proj i).hasFDerivAt.comp p.1 hG).comp p
    (ContinuousLinearMap.fst ℝ E ((I → ℝ) × (J → ℝ))).hasFDerivAt).add
    (((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (I → ℝ) (J → ℝ))).comp
      (ContinuousLinearMap.snd ℝ E ((I → ℝ) × (J → ℝ)))).hasFDerivAt

theorem hasFDerivAt_equalityRow {H : E → J → ℝ} {H' : E →L[ℝ] (J → ℝ)}
    {p : Space E I J} (hH : HasFDerivAt H H' p.1) (j : J) :
    HasFDerivAt (fun z : Space E I J => H z.1 j + z.2.2 j) (equalityRow H' j) p := by
  exact (((ContinuousLinearMap.proj j).hasFDerivAt.comp p.1 hH).comp p
    (ContinuousLinearMap.fst ℝ E ((I → ℝ) × (J → ℝ))).hasFDerivAt).add
    (((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ (I → ℝ) (J → ℝ))).comp
      (ContinuousLinearMap.snd ℝ E ((I → ℝ) × (J → ℝ)))).hasFDerivAt

/-- Exact tangent-cone formula for inequalities and equalities with independent
free slacks. No regularity of the base feasible set is assumed. -/
theorem tangentCone_eq {S : Set E} {G : E → I → ℝ} {H : E → J → ℝ}
    {G' : E →L[ℝ] (I → ℝ)} {H' : E →L[ℝ] (J → ℝ)} {p : Space E I J}
    (hp : p ∈ feasible S G H) (hG : HasFDerivAt G G' p.1) (hH : HasFDerivAt H H' p.1) :
    posTangentConeAt (feasible S G H) p =
      linearized (posTangentConeAt S p.1) G H G' H' p := by
  ext d
  constructor
  · intro hd
    have hdx : d.1 ∈ posTangentConeAt S p.1 := by
      let X := ContinuousLinearMap.fst ℝ E ((I → ℝ) × (J → ℝ))
      have hm : X '' feasible S G H ⊆ S := by
        rintro _ ⟨z, hz, rfl⟩
        exact hz.1
      exact posTangentConeAt_mono hm (mapsTo_positive_tangent X.hasFDerivAt _ hd)
    refine ⟨hdx, ?_, ?_⟩
    · intro i hi
      have hm : IsLocalMinOn (fun z : Space E I J => G z.1 i + z.2.1 i) (feasible S G H) p := by
        filter_upwards [self_mem_nhdsWithin] with z hz
        change G p.1 i + p.2.1 i ≤ G z.1 i + z.2.1 i
        rw [hi]
        exact hz.2.1 i
      exact hm.hasFDerivWithinAt_nonneg (hasFDerivAt_inequalityRow hG i).hasFDerivWithinAt hd
    · intro j
      have hm : IsLocalMinOn (fun z : Space E I J => H z.1 j + z.2.2 j) (feasible S G H) p := by
        filter_upwards [self_mem_nhdsWithin] with z hz
        change H p.1 j + p.2.2 j ≤ H z.1 j + z.2.2 j
        rw [hp.2.2 j, hz.2.2 j]
      have hM : IsLocalMaxOn (fun z : Space E I J => H z.1 j + z.2.2 j) (feasible S G H) p := by
        filter_upwards [self_mem_nhdsWithin] with z hz
        change H z.1 j + z.2.2 j ≤ H p.1 j + p.2.2 j
        rw [hp.2.2 j, hz.2.2 j]
      exact le_antisymm
        (hM.hasFDerivWithinAt_nonpos (hasFDerivAt_equalityRow hH j).hasFDerivWithinAt hd)
        (hm.hasFDerivWithinAt_nonneg (hasFDerivAt_equalityRow hH j).hasFDerivWithinAt hd)
  · rintro ⟨hdx, hdg, hdh⟩
    let X := ContinuousLinearMap.fst ℝ E (I → ℝ)
    let U := ContinuousLinearMap.snd ℝ E (I → ℝ)
    let ψ : E × (I → ℝ) → Space E I J := fun z => (z.1, (z.2 - G z.1, -H z.1))
    let ψ' := X.prod ((U - G'.comp X).prod (-(H'.comp X)))
    let y : E × (I → ℝ) := (p.1, G p.1 + p.2.1)
    have hψ : HasFDerivAt ψ ψ' y :=
      X.hasFDerivAt.prodMk ((U.hasFDerivAt.sub (hG.comp y X.hasFDerivAt)).prodMk
        (hH.comp y X.hasFDerivAt).neg)
    have hbase : ψ y = p := by
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · change G p.1 + p.2.1 - G p.1 = p.2.1
          abel
        · funext j
          change -(H p.1 j) = p.2.2 j
          have he := hp.2.2 j
          linarith
    have hdir : ψ' (d.1, d.2.1 + G' d.1) = d := by
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · change d.2.1 + G' d.1 - G' d.1 = d.2.1
          abel
        · funext j
          change -(H' d.1 j) = d.2.2 j
          have he := hdh j
          change H' d.1 j + d.2.2 j = 0 at he
          linarith
    have hdprod : (d.1, d.2.1 + G' d.1) ∈
        posTangentConeAt (S ×ˢ {u : I → ℝ | ∀ i, 0 ≤ u i}) y := by
      apply mem_tangent_prod_orthant hp.1 hp.2.1 hdx
      intro i hi
      have he := hdg i hi
      change 0 ≤ d.2.1 i + G' d.1 i
      change 0 ≤ G' d.1 i + d.2.1 i at he
      linarith
    have hmaps : ψ '' (S ×ˢ {u : I → ℝ | ∀ i, 0 ≤ u i}) ⊆ feasible S G H := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨hz.1, (fun i => ?_), (fun j => ?_)⟩
      · change 0 ≤ G z.1 i + (z.2 i - G z.1 i)
        simpa using hz.2 i
      · change H z.1 j + -H z.1 j = 0
        exact add_neg_cancel _
    have ht := posTangentConeAt_mono hmaps (mapsTo_positive_tangent hψ _ hdprod)
    simpa only [hbase, hdir] using ht

/-- ACQ of the selected-disjunct system implies ACQ after adding the
nonselected disjuncts with their own slacks. -/
theorem acq_preserved {S L : Set E} {G : E → I → ℝ} {H : E → J → ℝ}
    {G' : E →L[ℝ] (I → ℝ)} {H' : E →L[ℝ] (J → ℝ)} {p : Space E I J}
    (hp : p ∈ feasible S G H) (hG : HasFDerivAt G G' p.1) (hH : HasFDerivAt H H' p.1)
    (hACQ : posTangentConeAt S p.1 = L) :
    posTangentConeAt (feasible S G H) p = linearized L G H G' H' p := by
  rw [tangentCone_eq hp hG hH, hACQ]

end ContinuousReformulation.SlackExtension
