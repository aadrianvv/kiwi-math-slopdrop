import KiwiLean.S0003.Thinning

/-! Testing finitely many earlier offsets at each marked site. A failed
truncation produces a single additional vacant site. Its label can be
charged to a marked center even if their neighborhoods overlap. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set MeasureTheory
namespace Mesh

variable {α Ω : Type*} [LinearOrder α] (G : Mesh α)

def earlier (i : α) : Finset α := (G.around i ∩ G.sites).filter (· < i)

lemma mem_earlier {j i : α} : j ∈ G.earlier i ↔ j ∈ G.around i ∧ j ∈ G.sites ∧ j < i := by
  simp only [earlier, Finset.mem_filter, Finset.mem_inter, and_assoc]

def test (A : α → Set Ω) (T : α → Finset α) (i : α) := A i ∩ noneHit A (T i)

lemma joint_subset_test (A : α → Set Ω) {T : α → Finset α} {s : Finset α}
    (sub : ∀ i ∈ s, T i ⊆ G.earlier i) :
    joint (G.keep A) s ⊆ joint (test A T) s := by
  intro w h
  refine mem_iInter₂.mpr fun i hi => ?_
  have e := mem_iInter₂.mp h i hi
  refine ⟨e.1,fun j hj => ?_⟩
  obtain ⟨g,b,c⟩ := G.mem_earlier.mp (sub i hi hj)
  exact e.2 j g b c

lemma omitted (A : α → Set Ω) (T : α → Finset α) (s : Finset α) :
    joint (test A T) s ⊆ joint (G.keep A) s ∪
      ⋃ i ∈ s, ⋃ j ∈ G.earlier i \ T i, joint A (insert j s) := by
  intro w h
  have H := mem_iInter₂.mp h
  by_cases e : ∃ i ∈ s, ∃ j ∈ G.earlier i \ T i, w ∈ A j
  · obtain ⟨i,hi,j,hj,d⟩ := e
    right
    refine mem_iUnion₂.mpr ⟨i,hi, mem_iUnion₂.mpr ⟨j,hj,mem_iInter₂.mpr ?_⟩⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|a
    · exact d
    exact (H k a).1
  left
  apply mem_iInter₂.mpr
  intro i hi
  refine ⟨(H i hi).1,fun j g hj d f => e ⟨i,hi,j,?_,f⟩⟩
  exact Finset.mem_sdiff.mpr ⟨G.mem_earlier.mpr ⟨g,hj,d⟩,fun a => (H i hi).2 j a f⟩

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma truncate_bound {A : α → Set Ω} {T : α → Finset α} {s : Finset α}
    (sub : ∀ i ∈ s, T i ⊆ G.earlier i) {r : ℝ}
    (extra : ∀ i ∈ s, (∑ j ∈ G.earlier i \ T i, P.real (joint A (insert j s))) ≤ r) :
    |P.real (joint (G.keep A) s) - P.real (joint (test A T) s)| ≤ s.card * r := by
  have B (i) (hi : i ∈ s) :
      P.real (⋃ j ∈ G.earlier i \ T i, joint A (insert j s)) ≤ r :=
    (measureReal_biUnion_finset_le _ _).trans (extra i hi)
  have H := ((measureReal_mono (μ := P) (G.omitted A T s)).trans
    (measureReal_union_le _ _)).trans (add_le_add le_rfl
      ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum B)))
  rw [Finset.sum_const,nsmul_eq_mul] at H
  rw [abs_of_nonpos (sub_nonpos.mpr (measureReal_mono (G.joint_subset_test A sub)))]
  linarith

end Mesh
end KiwiLean.S0003
