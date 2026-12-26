import KiwiLean.S0003.Bonferroni
import KiwiLean.S0003.SparseSets

/-! Suppress a hit when an earlier neighbour was hit. The first
hit survives, and any tuple of survivors is separated. A separated
tuple of hits lost to this operation has an additional hit nearby. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology

namespace Mesh

variable {α Ω : Type*} [LinearOrder α] (G : Mesh α)

def keep (A : α → Set Ω) (i : α) : Set Ω :=
  A i ∩ {ω | ∀ j ∈ G.around i, j ∈ G.sites → j < i → ω ∉ A j}

lemma keep_meas [MeasurableSpace Ω] {A : α → Set Ω} (h : ∀ i, MeasurableSet (A i))
    (i : α) : MeasurableSet (G.keep A i) := by
  apply (h i).inter
  simp only [ofPred_forall]
  exact (G.around i).measurableSet_biInter fun j _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => (h j).compl

lemma keep_none (A : α → Set Ω) : noneHit (G.keep A) G.sites = noneHit A G.sites := by
  ext ω
  constructor
  · intro h i hi b
    have H : (hits A G.sites ω).Nonempty := ⟨i,hits_mem.mpr ⟨hi,b⟩⟩
    let j := (hits A G.sites ω).min' H
    obtain ⟨c,d⟩ := hits_mem.mp (Finset.min'_mem _ H)
    apply h j c
    refine ⟨d,fun u _ hu k e => ?_⟩
    exact k.not_ge (Finset.min'_le _ _ (hits_mem.mpr ⟨hu,e⟩))
  exact fun h i hi b => h i hi b.1

lemma survivors {A : α → Set Ω} {t : Finset α} (b : t ⊆ G.sites) {ω : Ω}
    (h : ω ∈ joint (G.keep A) t) : G.Apart t := by
  intro i hi j hj d e
  have H := mem_iInter₂.mp h
  rcases lt_or_gt_of_ne d with l|l
  · exact (H j hj).2 i (G.symm e) (b hi) l (H i hi).1
  exact (H i hi).2 j e (b hj) l (H j hj).1

lemma kept_subset (A : α → Set Ω) (t : Finset α) :
    joint (G.keep A) t ⊆ joint A t := fun _ h => mem_iInter₂.mpr fun i a =>
  (mem_iInter₂.mp h i a).1

def fringe (t : Finset α) := (t.biUnion G.around ∩ G.sites) \ t

lemma lost (A : α → Set Ω) {t : Finset α} (b : G.Apart t) :
    joint A t ⊆ joint (G.keep A) t ∪ ⋃ j ∈ G.fringe t, joint A (insert j t) := by
  intro ω h
  have H := mem_iInter₂.mp h
  by_cases e : ∃ j ∈ G.fringe t, ω ∈ A j
  · obtain ⟨j,hj,d⟩ := e
    right
    refine mem_iUnion₂.mpr ⟨j,hj,mem_iInter₂.mpr ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|a
    · exact d
    exact H i a
  left
  apply mem_iInter₂.mpr
  intro i hi
  refine ⟨H i hi,fun j g hj d f => e ⟨j,?_,f⟩⟩
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨i,hi,g⟩,hj⟩,
    fun k => b i hi j k d.ne' g⟩

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma kept_moment (A : α → Set Ω) (k : ℕ) :
    moment P (G.keep A) G.sites k = ∑ t ∈ G.layer k, P.real (joint (G.keep A) t) := by
  symm
  apply Finset.sum_subset (fun t h => Finset.mem_powersetCard.mpr (G.layer_mem.mp h).1)
  intro t ht b
  have H := Finset.mem_powersetCard.mp ht
  have E : joint (G.keep A) t = ∅ := eq_empty_iff_forall_notMem.mpr fun _ h =>
    b (G.layer_mem.mpr ⟨H,G.survivors H.1 h⟩)
  rw [E,measureReal_empty]

lemma loss_bound {A : α → Set Ω} {t : Finset α} (b : G.Apart t)
    {r : ℝ} (extra : ∀ j ∈ G.fringe t, P.real (joint A (insert j t)) ≤ r) :
    |P.real (joint (G.keep A) t) - P.real (joint A t)| ≤ (G.fringe t).card*r := by
  have H := ((measureReal_mono (μ := P) (G.lost A b)).trans (measureReal_union_le _ _)).trans
    (add_le_add le_rfl ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum extra)))
  rw [Finset.sum_const,nsmul_eq_mul] at H
  rw [abs_of_nonpos (sub_nonpos.mpr (measureReal_mono (G.kept_subset A t)))]
  linarith

end Mesh
end KiwiLean.S0003
