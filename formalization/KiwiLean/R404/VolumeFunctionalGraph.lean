import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! R404 VOLUME: in a finite loopless directed graph of outdegree
at most one, a distinguished anchor can be left untouched while
some other vertex of indegree at most one is removed at each step.
This avoids integrating the anchored vertex or a cycle decomposition. -/

noncomputable section

open Set Finset Function
open scoped Classical BigOperators

namespace KiwiLean.R404.VolumeGraph

universe u v

variable {ι : Type u} [Fintype ι]

def outgoing (E : Finset (ι × ι)) (i : ι) := E.filter (fun e => e.1 = i)
def incoming (E : Finset (ι × ι)) (i : ι) := E.filter (fun e => e.2 = i)
def incident (E : Finset (ι × ι)) (i : ι) := E.filter (fun e => e.1 = i ∨ e.2 = i)
def surviving (E : Finset (ι × ι)) (i : ι) := E.filter (fun e => e.1 ≠ i ∧ e.2 ≠ i)

def OutDegreeOne (E : Finset (ι × ι)) : Prop := ∀ i, (outgoing E i).card ≤ 1

def Loopless (E : Finset (ι × ι)) : Prop := ∀ e ∈ E, e.1 ≠ e.2

theorem card_eq_sum_outgoing (E : Finset (ι × ι)) : E.card = ∑ i, (outgoing E i).card :=
  card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ => mem_univ _)

theorem card_eq_sum_incoming (E : Finset (ι × ι)) : E.card = ∑ i, (incoming E i).card :=
  card_eq_sum_card_fiberwise (f := Prod.snd) (fun _ _ => mem_univ _)

theorem card_edges_le (E : Finset (ι × ι)) (h : OutDegreeOne E) : E.card ≤ Fintype.card ι := by
  rw [card_eq_sum_outgoing]
  exact (Finset.sum_le_sum fun i _ => h i).trans_eq (by simp)

omit [Fintype ι] in
theorem card_incident_le_two (E : Finset (ι × ι)) (h : OutDegreeOne E) {i : ι}
    (hi : (incoming E i).card ≤ 1) : (incident E i).card ≤ 2 := by
  have he : incident E i = outgoing E i ∪ incoming E i := by
    ext z; simp [incident,outgoing,incoming,and_or_left]
  rw [he]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (h i) hi)

omit [Fintype ι] in
theorem incident_disjoint_surviving (E : Finset (ι × ι)) (i : ι) : Disjoint (incident E i) (surviving E i) := by
  rw [Finset.disjoint_left]
  intro e he hf
  obtain ⟨hl,hr⟩ := (mem_filter.mp hf).2
  exact ((mem_filter.mp he).2).elim hl hr

omit [Fintype ι] in
theorem incident_union_surviving (E : Finset (ι × ι)) (i : ι) : incident E i ∪ surviving E i = E := by
  ext e
  simp only [incident,surviving,Finset.mem_union,Finset.mem_filter]
  tauto

theorem exists_nonAnchor_incoming_le_one (E : Finset (ι × ι)) (h : OutDegreeOne E)
    (hLoop : Loopless E) (root : ι) (hV : 1 < Fintype.card ι) :
    ∃ i ≠ root, (incoming E i).card ≤ 1 := by
  let V := (Finset.univ : Finset ι).erase root
  have hVC : V.card = Fintype.card ι-1 := by simp [V]
  have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
  by_cases hsmall : Fintype.card ι ≤ 2
  · obtain ⟨i,hi⟩ := hVne
    refine ⟨i,(Finset.mem_erase.mp hi).1,?_⟩
    apply Finset.card_le_one_iff.mpr
    intro e f he hf
    obtain ⟨heE,heI⟩ := Finset.mem_filter.mp he
    obtain ⟨hfE,hfI⟩ := Finset.mem_filter.mp hf
    have hVe : e.1 ∈ (Finset.univ : Finset ι).erase i :=
      Finset.mem_erase.mpr ⟨fun he' => hLoop e heE (he'.trans heI.symm),mem_univ _⟩
    have hVf : f.1 ∈ (Finset.univ : Finset ι).erase i :=
      Finset.mem_erase.mpr ⟨fun hf' => hLoop f hfE (hf'.trans hfI.symm),mem_univ _⟩
    have hV₁ : ((Finset.univ : Finset ι).erase i).card ≤ 1 := by simp; omega
    exact Prod.ext (Finset.card_le_one_iff.mp hV₁ hVe hVf) (heI.trans hfI.symm)
  · by_contra! hBad
    have hL : 2*V.card ≤ E.card := by
      rw [card_eq_sum_incoming]
      calc
        _ = ∑ _ ∈ V, (2 : ℕ) := by simp [Nat.mul_comm]
        _ ≤ ∑ j ∈ V, (incoming E j).card :=
          Finset.sum_le_sum fun i hi => by have h' := hBad i (Finset.mem_erase.mp hi).1; omega
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ V) (by simp)
    have hU := card_edges_le E h
    omega

def Without (i : ι) := {j : ι // j ≠ i}

instance (i : ι) : Fintype (Without i) := Subtype.fintype _

theorem card_without (i : ι) : Fintype.card (Without i) = Fintype.card ι-1 := by
  unfold Without
  rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]

def edgeProjection (i : ι) (e : Without i × Without i) : ι × ι := (e.1.val,e.2.val)

omit [Fintype ι] in
theorem edgeProjection_injective (i : ι) : Injective (edgeProjection i) :=
  fun _ _ he => Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))

def removeVertex (E : Finset (ι × ι)) (i : ι) : Finset (Without i × Without i) :=
  Finset.univ.filter fun e => edgeProjection i e ∈ E

theorem removeVertex_image (E : Finset (ι × ι)) (i : ι) :
    (removeVertex E i).image (edgeProjection i) = surviving E i := by
  ext z
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    rw [removeVertex,Finset.mem_filter] at hp
    exact Finset.mem_filter.mpr ⟨hp.2,p.1.property,p.2.property⟩
  · intro h
    obtain ⟨hE,h₁,h₂⟩ := Finset.mem_filter.mp h
    refine Finset.mem_image.mpr ⟨(⟨z.1,h₁⟩,⟨z.2,h₂⟩),?_,rfl⟩
    rw [removeVertex,Finset.mem_filter]
    exact ⟨mem_univ _,hE⟩

theorem removeVertex_loopless (E : Finset (ι × ι)) (i : ι) (h : Loopless E) :
    Loopless (removeVertex E i) := by
  intro p hp he
  rw [removeVertex,Finset.mem_filter] at hp
  exact h (edgeProjection i p) hp.2 (congrArg Subtype.val he)

theorem removeVertex_outDegreeOne (E : Finset (ι × ι)) (i : ι) (h : OutDegreeOne E) :
    OutDegreeOne (removeVertex E i) := by
  intro j
  have hs : (outgoing (removeVertex E i) j).image (edgeProjection i) ⊆ outgoing E j.val := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hp',he⟩ := Finset.mem_filter.mp hp
    rw [removeVertex,Finset.mem_filter] at hp'
    exact Finset.mem_filter.mpr ⟨hp'.2,congrArg Subtype.val he⟩
  have hh := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ (edgeProjection_injective i)] at hh
  exact hh.trans (h j.val)

variable {β : Type v} [Fintype β]

def AnchoredAssignment (root : ι) (b : β) := {x : ι → β // x root = b}

instance (root : ι) (b : β) : Fintype (AnchoredAssignment root b) := Subtype.fintype _

def deleteAssignmentEquiv (root j : ι) (b : β) (hj : root ≠ j) :
    AnchoredAssignment root b ≃ β × AnchoredAssignment (⟨root,hj⟩ : Without j) b where
  toFun x := (x.val j,⟨fun i => x.val i.val,x.property⟩)
  invFun x := ⟨fun i => if hi : i = j then x.1 else x.2.val ⟨i,hi⟩,by
    simp only [dite_eq_right hj]
    exact x.2.property⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    by_cases h : i = j
    · simp [h]
    · simp [h]
  right_inv x := by
    apply Prod.ext
    · simp
    · apply Subtype.ext
      funext i
      simp only [i.property,dite_eq_right,not_false_eq_true]

omit [Fintype ι] [Fintype β] in
theorem deleteAssignmentEquiv_symm_same (root j : ι) (b : β) (hj : root ≠ j)
    (y : β) (x : AnchoredAssignment (⟨root,hj⟩ : Without j) b) :
    ((deleteAssignmentEquiv root j b hj).symm (y,x)).val j = y := by
  change (if h : j = j then y else x.val ⟨j,h⟩) = y
  rw [dite_eq_left rfl]

omit [Fintype ι] [Fintype β] in
theorem deleteAssignmentEquiv_symm_other (root j : ι) (b : β) (hj : root ≠ j)
    (y : β) (x : AnchoredAssignment (⟨root,hj⟩ : Without j) b) (i : Without j) :
    ((deleteAssignmentEquiv root j b hj).symm (y,x)).val i.val = x.val i := by
  change (if h : i.val = j then y else x.val ⟨i.val,h⟩) = x.val i
  rw [dite_eq_right i.property]
  rfl

#print axioms exists_nonAnchor_incoming_le_one
#print axioms removeVertex_outDegreeOne
#print axioms deleteAssignmentEquiv

end KiwiLean.R404.VolumeGraph
