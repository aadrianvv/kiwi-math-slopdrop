import Mathlib.Tactic
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite periodic packing incidence. This works over any finite additive
group and is separate from the planar/lattice geometry and charging lemmas. -/
namespace KiwiLean.AuditA4
open scoped BigOperators

variable {ι G : Type*} [DecidableEq ι] [DecidableEq G] [AddCommGroup G]

def diff (s t : Finset G) : Finset G :=
  (s ×ˢ t).image (fun z => z.1-z.2)

def hitAnchors (S : ι → Finset G) (a : ι × G) (c : ι) : Finset G :=
  (diff (S a.1) (S c)).map (Equiv.addLeft a.2).toEmbedding

def blockers (S : ι → Finset G) (F : Finset (ι × G)) (c : ι) (x : G) : Finset (ι × G) :=
  F.filter (fun a => x ∈ hitAnchors S a c)

def maximalAt (S : ι → Finset G) (F : Finset (ι × G)) (c : ι) : Prop :=
  ∀ x : G, (blockers S F c x).Nonempty

omit [DecidableEq ι] in
theorem mem_hitAnchors {S : ι → Finset G} {a : ι × G} {c : ι} {x : G} :
    x∈hitAnchors S a c ↔ ∃ u∈S a.1, ∃ v∈S c, a.2+u=x+v := by
  constructor
  · intro hx
    obtain ⟨z,hz,he⟩ := Finset.mem_map.mp hx
    obtain ⟨⟨u,v⟩,hu,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hu
    change a.2+(u-v)=x at he
    exact ⟨u,hu,v,hv,by rw [← he]; abel⟩
  · rintro ⟨u,hu,v,hv,he⟩
    refine Finset.mem_map.mpr ⟨u-v,Finset.mem_image.mpr ⟨(u,v),Finset.mem_product.mpr ⟨hu,hv⟩,rfl⟩,?_⟩
    change a.2+(u-v)=x
    rw [← add_sub_assoc,he,add_sub_cancel_right]

omit [DecidableEq ι] in
theorem hitAnchors_card (S : ι → Finset G) (a : ι × G) (c : ι) :
    (hitAnchors S a c).card=(diff (S a.1) (S c)).card := by
  simp [hitAnchors]

variable [Fintype G]

omit [DecidableEq ι] in
theorem blockers_double_count (S : ι → Finset G) (F : Finset (ι × G)) (c : ι) :
    (∑ x : G,(blockers S F c x).card)=∑ a∈F,(diff (S a.1) (S c)).card := by
  simp only [blockers,Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  have E := Finset.card_filter (s:=(Finset.univ : Finset G)) (p:=fun x => x∈hitAnchors S a c)
  have HI : ((Finset.univ : Finset G).filter (fun x => x∈hitAnchors S a c))=hitAnchors S a c := by simp
  rw [HI,hitAnchors_card] at E
  exact E.symm

omit [DecidableEq ι] in
theorem surplus_double_count (S : ι → Finset G) (F : Finset (ι × G)) (c : ι)
    (h : maximalAt S F c) :
    Fintype.card G+(∑ x : G,((blockers S F c x).card-1))=
      ∑ a∈F,(diff (S a.1) (S c)).card := by
  rw [← blockers_double_count S F c,show Fintype.card G=(∑ _ : G, (1:ℕ)) by simp,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have hx : 0<(blockers S F c x).card := Finset.card_pos.mpr (h x)
  omega

variable [Fintype ι]

omit [Fintype G] in
theorem blockers_type_count (S : ι → Finset G) (F : Finset (ι × G)) (c : ι) :
    (∑ a∈F,(diff (S a.1) (S c)).card)=
      ∑ i : ι,(F.filter (fun a => a.1=i)).card * (diff (S i) (S c)).card := by
  rw [← Finset.sum_fiberwise_of_maps_to (g:=Prod.fst) (t:=Finset.univ) (by simp)]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ _ ∈ F.filter (fun a => a.1=i),(diff (S i) (S c)).card := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [(Finset.mem_filter.mp ha).2]
    _ = _ := by simp


#print axioms surplus_double_count
#print axioms blockers_type_count
end KiwiLean.AuditA4
