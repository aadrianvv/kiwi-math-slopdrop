import KiwiLean.R191.OverlapMoment
import KiwiLean.R191.CapMeasurability
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# R191 §4: explicit visible-facet events

We use a normalized supporting halfspace for which all old points lie on
the inner side, the defining points lie on the hyperplane, and the fresh
point lies strictly outside. We require affine independence of the defining
points together with the fresh point, so they identify an oriented cut.

The closed and open conditions on the cutting parameters and sample form a
locally closed subset of a finite-dimensional space. It is σ-compact, so
its projection to the sample is Borel. This avoids measurable selection.
-/

open MeasureTheory Finset

noncomputable section

namespace KiwiLean.R191

variable {d n l : ℕ}

/-- Enumerate exactly the first set, fresh indices of the second, and rest.
The last block is disjoint from both defining sets. -/
theorem exists_overlap_order {I J : Finset (Fin n)} (hi : I.card = d) (hj : J.card = d)
    (hl : (I ∩ J).card = l) :
    ∃ e : ((Fin d ⊕ Fin (d-l)) ⊕ Fin (n-(2*d-l))) ≃ Fin n,
      (∀ a, e (.inl (.inl a)) ∈ I) ∧ (∀ b, e (.inl (.inr b)) ∈ J) ∧
      (∀ i ∈ I, ∃ a, e (.inl (.inl a)) = i) ∧ (∀ r, e (.inr r) ∉ I ∪ J) := by
  let a := (equivFinOfCardEq hi).symm
  let b := (equivFinOfCardEq (show (J \ I).card = d-l by rw [card_sdiff,hj,hl])).symm
  have hc : (I ∪ J).card = 2*d-l := by
    have := card_union_add_card_inter I J
    omega
  let c := (equivFinOfCardEq (show (I ∪ J)ᶜ.card = n-(2*d-l) by
    rw [card_compl, Fintype.card_fin, hc])).symm
  let f : ((Fin d ⊕ Fin (d-l)) ⊕ Fin (n-(2*d-l))) → Fin n :=
    Sum.elim (Sum.elim (fun i => (a i).val) (fun j => (b j).val)) (fun k => (c k).val)
  have hia (i : Fin n) (h : i ∈ I) : ∃ k, f (.inl (.inl k)) = i := by
    obtain ⟨k,hk⟩ := a.surjective ⟨i,h⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  have hf : Function.Surjective f := by
    intro i
    by_cases h : i ∈ I
    · obtain ⟨k,hk⟩ := hia i h
      exact ⟨.inl (.inl k),hk⟩
    by_cases h' : i ∈ J
    · obtain ⟨k,hk⟩ := b.surjective ⟨i,mem_sdiff.mpr ⟨h',h⟩⟩
      exact ⟨.inl (.inr k), congrArg Subtype.val hk⟩
    · obtain ⟨k,hk⟩ := c.surjective ⟨i,mem_compl.mpr (by simp [h,h'])⟩
      exact ⟨.inr k, congrArg Subtype.val hk⟩
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨hf, ?_⟩
    simp only [Fintype.card_sum, Fintype.card_fin]
    have h₁ := card_le_univ (I ∪ J)
    rw [Fintype.card_fin] at h₁
    have h₂ := card_le_card (inter_subset_left : I ∩ J ⊆ I)
    omega
  exact ⟨Equiv.ofBijective f hbij, fun i => (a i).property,
    fun j => (mem_sdiff.mp (b j).property).1, hia,
    fun k => mem_compl.mp (c k).property⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Tuple consisting of x and the d defining points. -/
def facetTuple (I : Finset (Fin n)) (z : E × (Fin n → E)) (i : Option I) : E :=
  i.elim z.1 (fun j => z.2 j.val)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem facetTuple_range (I : Finset (Fin n)) (z : E × (Fin n → E)) :
    Set.range (facetTuple I z) = insert z.1 (z.2 '' (I : Set (Fin n))) := by
  ext x
  constructor
  · rintro ⟨(_|i),rfl⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨i.val,i.property,rfl⟩
  · rintro (rfl|⟨i,hi,rfl⟩)
    · exact ⟨none,rfl⟩
    · exact ⟨some ⟨i,hi⟩,rfl⟩

theorem facetTuple_spans [FiniteDimensional ℝ E] {I : Finset (Fin n)}
    (hi : I.card = Module.finrank ℝ E) {z : E × (Fin n → E)}
    (ha : AffineIndependent ℝ (facetTuple I z)) :
    affineSpan ℝ (insert z.1 (z.2 '' (I : Set (Fin n)))) = ⊤ := by
  rw [← facetTuple_range, ha.affineSpan_eq_top_iff_card_eq_finrank_add_one]
  simp [hi]

variable [MeasurableSpace E] (μ : Measure E) (K : Set E) (t : ℝ)

/-- The closed supporting conditions and volume upper threshold. -/
def supportingCuts (I : Finset (Fin n)) : Set ((E × (Fin n → E)) × CutParams E) :=
  {v | v.2 ∈ normalizedCuts μ K (ENNReal.ofReal t) ∧ v.1.1 ∈ K ∧
    (∀ i, v.1.2 i ∈ K ∧ v.2.1 (v.1.2 i) ≤ v.2.2) ∧
    ∀ i ∈ I, v.2.2 = v.2.1 (v.1.2 i)}

/-- Strict visibility, affine independence and the lower threshold, waived
for the initial shell. -/
def exteriorCuts (I : Finset (Fin n)) : Set ((E × (Fin n → E)) × CutParams E) :=
  {v | AffineIndependent ℝ (facetTuple I v.1) ∧ v.2.2 < v.2.1 v.1.1 ∧
    (n*t ≤ 1 ∨ ENNReal.ofReal (t/2) < μ {z | z ∈ K ∧ v.2.2 < v.2.1 z})}

/-- The event that the specified d-subset defines a visible supporting
facet in the shell. In general position each such facet is counted once. -/
def facetEvent (I : Finset (Fin n)) : Set (E × (Fin n → E)) :=
  Prod.fst '' (supportingCuts μ K t I ∩ exteriorCuts μ K t I)

theorem mem_facetEvent {I : Finset (Fin n)} {x : E} {y : Fin n → E} :
    (x,y) ∈ facetEvent μ K t I ↔
      ∃ p : CutParams E, p ∈ normalizedCuts μ K (ENNReal.ofReal t) ∧ x ∈ K ∧
        (∀ i, y i ∈ K ∧ p.1 (y i) ≤ p.2) ∧
        (∀ i ∈ I, p.2 = p.1 (y i)) ∧
        AffineIndependent ℝ (facetTuple I (x,y)) ∧ p.2 < p.1 x ∧
        (n*t ≤ 1 ∨ ENNReal.ofReal (t/2) < μ {z | z ∈ K ∧ p.2 < p.1 z}) := by
  constructor
  · rintro ⟨⟨z,p⟩, ⟨⟨hp,hx,hy,hI⟩,ha,hout,hlo⟩, he⟩
    change z = (x,y) at he
    subst z
    exact ⟨p,hp,hx,hy,hI,ha,hout,hlo⟩
  · rintro ⟨p,hp,hx,hy,hI,ha,hout,hlo⟩
    exact ⟨((x,y),p), ⟨⟨hp,hx,hy,hI⟩,ha,hout,hlo⟩,rfl⟩

variable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] {K}

theorem isClosed_supportingCuts (hK : IsClosed K) (I : Finset (Fin n)) :
    IsClosed (supportingCuts μ K t I) := by
  let X := (E × (Fin n → E)) × CutParams E
  have hcoord (i : Fin n) : Continuous (fun v : X => v.1.2 i) :=
    (continuous_apply i).comp continuous_fst.snd
  have hval (i : Fin n) : Continuous (fun v : X => v.2.1 (v.1.2 i)) :=
    continuous_snd.fst.clm_apply (hcoord i)
  have hs : IsClosed {v : X | ∀ i, v.1.2 i ∈ K ∧ v.2.1 (v.1.2 i) ≤ v.2.2} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => (hK.preimage (hcoord i)).inter
      (isClosed_le (hval i) continuous_snd.snd)
  have he : IsClosed {v : X | ∀ i ∈ I, v.2.2 = v.2.1 (v.1.2 i)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq continuous_snd.snd (hval i)
  exact ((isCompact_normalizedCuts μ hK.measurableSet _).isClosed.preimage
    continuous_snd).inter ((hK.preimage continuous_fst.fst).inter (hs.inter he))

theorem isOpen_exteriorCuts (hK : IsClosed K) (I : Finset (Fin n)) :
    IsOpen (exteriorCuts μ K t I) := by
  let X := (E × (Fin n → E)) × CutParams E
  have hcoord : Continuous (fun v : X => facetTuple I v.1) := by
    refine continuous_pi fun i => ?_
    cases i with
    | none => exact continuous_fst.fst
    | some j => exact (continuous_apply j.val).comp continuous_fst.snd
  have ha : IsOpen {v : X | AffineIndependent ℝ (facetTuple I v.1)} :=
    isOpen_setOfPred_affineIndependent.preimage hcoord
  have hv : IsOpen {v : X | v.2.2 < v.2.1 v.1.1} :=
    isOpen_lt continuous_snd.snd (continuous_snd.fst.clm_apply continuous_fst.fst)
  have hl : IsOpen {v : X | n*t ≤ 1 ∨
      ENNReal.ofReal (t/2) < μ {z | z ∈ K ∧ v.2.2 < v.2.1 z}} := by
    by_cases ht : n*t ≤ 1
    · simp [ht]
    simp only [ht, false_or]
    convert (isClosed_strictCut_sublevel μ hK.measurableSet (ENNReal.ofReal (t/2))).isOpen_compl.preimage
      (continuous_snd : Continuous (Prod.snd : X → CutParams E)) using 1
    ext v
    change ENNReal.ofReal (t/2) < μ {z | z ∈ K ∧ v.2.2 < v.2.1 z} ↔
      ¬ μ {z | z ∈ K ∧ v.2.2 < v.2.1 z} ≤ ENNReal.ofReal (t/2)
    exact lt_iff_not_ge
  exact ha.inter (hv.inter hl)

theorem measurableSet_facetEvent (hK : IsClosed K) (I : Finset (Fin n)) :
    MeasurableSet (facetEvent μ K t I) := by
  have hloc := (isClosed_supportingCuts μ t hK I).isLocallyClosed.inter
    (isOpen_exteriorCuts μ t hK I).isLocallyClosed
  let := hloc.locallyCompactSpace
  have hs := isSigmaCompact_iff_sigmaCompactSpace.mpr (inferInstance :
    SigmaCompactSpace (supportingCuts μ K t I ∩ exteriorCuts μ K t I : Set _))
  obtain ⟨S,hS,he⟩ := hs.image continuous_fst
  unfold facetEvent
  rw [← he]
  exact MeasurableSet.iUnion fun i => (hS i).measurableSet

end KiwiLean.R191
