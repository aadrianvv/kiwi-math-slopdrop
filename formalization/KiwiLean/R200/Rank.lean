import KiwiLean.R200.Probability

namespace KiwiLean.R200

open KiwiLean.R209

variable {α β : Type*}

theorem commonOrderLength_congr_codomain [Fintype α] {β γ δ ε : Type*}
    [LT β] [LT γ] [LT δ] [LT ε]
    {left : α → β} {right : α → γ} {left' : α → δ} {right' : α → ε}
    (hl : ∀ a b, left a < left b ↔ left' a < left' b)
    (hr : ∀ a b, right a < right b ↔ right' a < right' b) :
    commonOrderLength left right = commonOrderLength left' right' := by
  apply le_antisymm
  · apply commonOrderLength_le
    intro s hs
    apply card_le_commonOrderLength (left := left') (right := right')
    intro a ha b hb
    rw [← hl, ← hr]
    exact hs a ha b hb
  · apply commonOrderLength_le
    intro s hs
    apply card_le_commonOrderLength (left := left) (right := right)
    intro a ha b hb
    rw [hl, hr]
    exact hs a ha b hb

noncomputable def keyRank [Fintype α] [LinearOrder β] (key : α → β)
    (hinj : Function.Injective key) : α → Fin (Fintype.card α) := by
  classical
  let hcard : (Finset.univ.image key).card = Fintype.card α := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  exact fun a => ((Finset.univ.image key).orderIsoOfFin hcard).symm
    ⟨key a, by simp⟩

theorem keyRank_lt_iff [Fintype α] [LinearOrder β] (key : α → β)
    (hinj : Function.Injective key) (a b : α) :
    keyRank key hinj a < keyRank key hinj b ↔ key a < key b := by
  classical
  let hcard : (Finset.univ.image key).card = Fintype.card α := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  change ((Finset.univ.image key).orderIsoOfFin hcard).symm _ <
    ((Finset.univ.image key).orderIsoOfFin hcard).symm _ ↔ _
  exact ((Finset.univ.image key).orderIsoOfFin hcard).symm.lt_iff_lt

theorem keyRank_injective [Fintype α] [LinearOrder β] (key : α → β)
    (hinj : Function.Injective key) : Function.Injective (keyRank key hinj) := by
  classical
  intro a b hab
  apply hinj
  let hcard : (Finset.univ.image key).card = Fintype.card α := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  change ((Finset.univ.image key).orderIsoOfFin hcard).symm _ =
    ((Finset.univ.image key).orderIsoOfFin hcard).symm _ at hab
  exact congrArg Subtype.val (((Finset.univ.image key).orderIsoOfFin hcard).symm.injective hab)

theorem commonOrderLength_keyRank [Fintype α] [LinearOrder β] [LinearOrder γ]
    (left : α → β) (right : α → γ) (hleft : Function.Injective left)
    (hright : Function.Injective right) :
    commonOrderLength left right = commonOrderLength (keyRank left hleft) (keyRank right hright) := by
  apply commonOrderLength_congr_codomain
  · exact fun a b => (keyRank_lt_iff left hleft a b).symm
  · exact fun a b => (keyRank_lt_iff right hright a b).symm

noncomputable def keyPermutation [Fintype α] [LinearOrder β]
    (e : α ≃ Fin (Fintype.card α)) (key : α → β) (hinj : Function.Injective key) :
    Equiv.Perm (Fin (Fintype.card α)) := by
  classical
  apply Equiv.ofBijective (keyRank key hinj ∘ e.symm)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨(keyRank_injective key hinj).comp e.symm.injective, by simp⟩

theorem commonOrderLength_keyPermutation [Fintype α] [LinearOrder β] [LinearOrder γ]
    (e : α ≃ Fin (Fintype.card α)) (left : α → β) (right : α → γ)
    (hleft : Function.Injective left) (hright : Function.Injective right) :
    commonOrderLength left right =
      commonOrderLength (keyPermutation e left hleft) (keyPermutation e right hright) := by
  rw [commonOrderLength_keyRank left right hleft hright]
  simpa only [keyPermutation, Equiv.coe_ofBijective, Function.comp_def, Equiv.symm_apply_apply] using
    (commonOrderLength_comp_equiv e (keyPermutation e left hleft) (keyPermutation e right hright))

end KiwiLean.R200
