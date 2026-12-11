import KiwiLean.WordTrees.Wave53_1Mobius

namespace KiwiLean.Wave53_1
open Function
variable {X : Type*} [DecidableEq X] [Fintype X]

def CycleSelection (F : X → X) := {C : Finset (Finset X) // C⊆cycles F}

def EquippedSubset (F : X → X) :=
  Σ S : Finset X, {σ : Equiv.Perm S // ∀ x : S,F x.val=(σ x).val}

noncomputable def cycleSelectionEquipped (F : X → X) (C : CycleSelection F) :
    EquippedSubset F := by
  let S := C.val.biUnion id
  have h := (cycle_union_iff_bijOn F S).mp ⟨C.val,C.property,rfl⟩
  let g : S → S := fun x => ⟨F x.val,h.1 x.property⟩
  have bij : Bijective g := by
    refine ⟨fun a b e => Subtype.ext (h.2.1 a.property b.property (congrArg Subtype.val e)),?_⟩
    intro y
    obtain ⟨x,hx,hxy⟩ := h.2.2 y.property
    exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩
  exact ⟨S,⟨Equiv.ofBijective g bij,fun _ => rfl⟩⟩

omit [DecidableEq X] [Fintype X] in
theorem equippedSubset_inj (F : X → X) {a b : EquippedSubset F} (h : a.1=b.1) :
    a=b := by
  obtain ⟨a,⟨σ,hs⟩⟩ := a
  obtain ⟨b,⟨π,hp⟩⟩ := b
  dsimp at h
  subst b
  have he : σ=π := by
    ext x
    exact (hs x).symm.trans (hp x)
  subst π
  rfl

omit [DecidableEq X] [Fintype X] in
theorem equippedSubset_bijOn (F : X → X) (a : EquippedSubset F) :
    Set.BijOn F (a.1 : Set X) a.1 := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    let z : a.1 := ⟨x,hx⟩
    rw [show F x=(a.2.val z).val from a.2.property z]
    exact (a.2.val z).property
  · intro x hx y hy hxy
    let x' : a.1 := ⟨x,hx⟩
    let y' : a.1 := ⟨y,hy⟩
    have eq : ((a.2.val x').val)=((a.2.val y').val) :=
      (a.2.property x').symm.trans (hxy.trans (a.2.property y'))
    exact congrArg Subtype.val (a.2.val.injective (Subtype.ext eq))
  · intro y hy
    obtain ⟨x,e⟩ := a.2.val.surjective ⟨y,hy⟩
    exact ⟨x.val,x.property,(a.2.property x).trans (congrArg Subtype.val e)⟩

noncomputable def cycleSelectionEquiv (F : X → X) : CycleSelection F ≃ EquippedSubset F :=
  Equiv.ofBijective (cycleSelectionEquipped F) (by
    constructor
    · intro C D e
      exact Subtype.ext (selected_cycles_unique F C.property D.property (congrArg Sigma.fst e))
    · intro a
      obtain ⟨C,hC,hv⟩ := (cycle_union_iff_bijOn F a.1).mpr (equippedSubset_bijOn F a)
      exact ⟨⟨C,hC⟩,equippedSubset_inj F hv⟩)

@[simp] theorem cycleSelectionEquiv_fst (F : X → X) (C : CycleSelection F) :
    ((cycleSelectionEquiv F) C).1=C.val.biUnion id := rfl

#print axioms cycleSelectionEquiv
end KiwiLean.Wave53_1
