module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerComponentH

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
open scoped Classical
variable {E : Type*} [Finite E]

def restrictGroundIn (M : Matroid E) {A : Set E} (hA : A⊆M.E) :
    (M ↾ A).E → M.E := fun x => ⟨x.val,hA x.property⟩

theorem restrict_circuitRel_iff {M : Matroid E} {A B : Set E}
    (h : RankSplit (zRank M) M.E A B) (hA : A⊆M.E) (x y : (M ↾ A).E) :
    circuitRel (M ↾ A) x y ↔ circuitRel M (restrictGroundIn M hA x) (restrictGroundIn M hA y) := by
  constructor
  · intro H
    rcases H with rfl | ⟨C,hC,hx,hy⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨C,((restrict_isCircuit_iff hA).mp hC).1,hx,hy⟩
  · intro H
    rcases H with H | ⟨C,hC,hx,hy⟩
    · exact Or.inl (Subtype.ext (congrArg (fun v : M.E => v.val) H))
    · have hCA : C⊆A := (rankSplit_no_crossing_circuit h hC).resolve_right (fun hCB =>
        Set.disjoint_left.mp h.2.2.1 x.property (hCB hx))
      exact Or.inr ⟨C,(restrict_isCircuit_iff hA).mpr ⟨hC,hCA⟩,hx,hy⟩

def componentInLeft {M : Matroid E} {A B : Set E}
    (h : RankSplit (zRank M) M.E A B) (hA : A⊆M.E) :
    Quotient (circuitSetoid (M ↾ A)) → Quotient (circuitSetoid M) :=
  Quotient.map (restrictGroundIn M hA) (fun _ _ H => (restrict_circuitRel_iff h hA _ _).mp H)

theorem componentInLeft_injective {M : Matroid E} {A B : Set E}
    (h : RankSplit (zRank M) M.E A B) (hA : A⊆M.E) :
    Function.Injective (componentInLeft h hA) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro a b H
  exact Quotient.sound ((restrict_circuitRel_iff h hA _ _).mpr (Quotient.exact H))

theorem componentIn_disjoint {M : Matroid E} {A B : Set E}
    (h : RankSplit (zRank M) M.E A B) (hA : A⊆M.E) (hB : B⊆M.E)
    (x : Quotient (circuitSetoid (M ↾ A))) (y : Quotient (circuitSetoid (M ↾ B))) :
    componentInLeft h hA x ≠ componentInLeft (rankSplit_swap h) hB y := by
  refine Quotient.inductionOn₂ x y ?_
  intro a b H
  have K : circuitRel M (restrictGroundIn M hA a) (restrictGroundIn M hB b) := Quotient.exact H
  rcases K with eq | ⟨C,hC,ha,hb⟩
  · exact Set.disjoint_left.mp h.2.2.1 a.property
      (show a.val∈B by have hEq : a.val=b.val := congrArg (fun v : M.E => v.val) eq; rw [hEq]; exact b.property)
  · rcases rankSplit_no_crossing_circuit h hC with hCA | hCB
    · exact Set.disjoint_left.mp h.2.2.1 (hCA hb) b.property
    · exact Set.disjoint_left.mp h.2.2.1 a.property (hCB ha)

theorem componentCount_rankSplit {M : Matroid E} {A B : Set E}
    (h : RankSplit (zRank M) M.E A B) :
    circuitComponentCount M = circuitComponentCount (M ↾ A)+circuitComponentCount (M ↾ B) := by
  have hA : A⊆M.E := h.2.2.2.1 ▸ subset_union_left
  have hB : B⊆M.E := h.2.2.2.1 ▸ subset_union_right
  let L := componentInLeft h hA
  let R := componentInLeft (rankSplit_swap h) hB
  have hj : Function.Injective (Sum.elim L R) := by
    intro x y H
    cases x with
    | inl a =>
      cases y with
      | inl b => exact congrArg Sum.inl (componentInLeft_injective h hA H)
      | inr b => exact (componentIn_disjoint h hA hB a b H).elim
    | inr a =>
      cases y with
      | inl b => exact (componentIn_disjoint h hA hB b a H.symm).elim
      | inr b => exact congrArg Sum.inr (componentInLeft_injective (rankSplit_swap h) hB H)
  have hs : Function.Surjective (Sum.elim L R) := by
    intro x
    refine Quotient.inductionOn x ?_
    intro a
    have H : a.val∈A∪B := h.2.2.2.1.symm ▸ a.property
    rcases H with ha | hb
    · exact ⟨.inl (Quotient.mk _ ⟨a.val,ha⟩),rfl⟩
    · exact ⟨.inr (Quotient.mk _ ⟨a.val,hb⟩),rfl⟩
  unfold circuitComponentCount
  rw [←Nat.card_sum]
  exact (Nat.card_congr (Equiv.ofBijective (Sum.elim L R) ⟨hj,hs⟩)).symm

#print axioms componentCount_rankSplit
end KiwiLean.Speyer.Structure
