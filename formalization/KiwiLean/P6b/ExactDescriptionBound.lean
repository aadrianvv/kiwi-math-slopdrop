import KiwiLean.P6b.ExactInterleavings
import KiwiLean.P6b.ExactZeroSlots
import KiwiLean.P6b.ExactWordInjection

/-! A descriptor bound directly on any finite collection of original
interleavings having the same number of touched positions. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6b.ExactWordInversion Finset
open scoped Classical
noncomputable section

variable {k n v : ℕ} {m : Fin k → ℕ}

private theorem slot_lengths {p : ℕ → ℕ} (u : Slot p ≃ Fin n)
    (E : Fin v ≃ touched u) (a : ℕ) :
    (leftSlots u a).card ≤ v ∧ (rightSlots u a).card ≤ v := by
  have hh (S : Finset (Fin (p a))) (h : ∀ i ∈ S, (⟨a,i⟩ : Slot p) ∈ touched u) :
      S.card ≤ v := by
    let f (z : S) : Fin v := E.symm ⟨⟨a,z.val⟩,h _ z.property⟩
    have hi : Function.Injective f := by
      intro x y he
      have hh := congrArg Subtype.val (E.symm.injective he)
      exact Subtype.ext (Fin.ext (congrArg (fun z : Slot p ↦ z.2.val) hh))
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f hi
  exact ⟨hh _ (fun _ hi ↦ Or.inl ((mem_leftSlots ..).mp hi)),
    hh _ (fun _ hi ↦ Or.inr ((mem_rightSlots ..).mp hi))⟩

theorem touched_order {p : ℕ → ℕ} (u : Slot p ≃ Fin n) (hv : Nat.card (touched u) = v) :
    ∃ E : Fin v ≃ touched u, StrictMono fun j ↦ u (E j).val := by
  let : Fintype (Slot p) := Fintype.ofEquiv _ u.symm
  let f (z : touched u) : Fin n := u z.val
  have hf : Function.Injective f := fun _ _ h ↦ Subtype.ext (u.injective h)
  let A := Equiv.ofInjective f hf
  have hc : Fintype.card (Set.range f) = v := by
    rwa [← Fintype.card_congr A,← Nat.card_eq_fintype_card]
  let E := monoEquivOfFin (Set.range f) hc
  refine ⟨E.toEquiv.trans A.symm,?_⟩
  have he (j : Fin v) : u ((E.toEquiv.trans A.symm) j).val = (E j).val :=
    Equiv.apply_ofInjective_symm hf (E j)
  intro i j hij
  have hlt : (E i).val < (E j).val := E.strictMono hij
  rw [← he i,← he j] at hlt
  exact hlt

def touchedCount (w : Interleaving m n) := Nat.card (touched (wide (sorted w.property)))

theorem wide_word_injective :
    Function.Injective (fun w : Interleaving m n ↦ wide (sorted w.property)) := by
  intro u w he
  apply Subtype.ext
  exact (paint_sorted u.property).symm.trans ((congrArg paint (wide_injective he)).trans
    (paint_sorted w.property))

theorem description_bound (P : Finset (Interleaving m n))
    (hP : ∀ w ∈ P, touchedCount w = v) : P.card ≤ (v+1)^(2*k)*k^v := by
  let f (w : P) := wide (sorted w.val.property)
  let U := Set.range f
  have hu : ∀ u : U, respects u.val := by
    rintro ⟨_,w,rfl⟩
    exact wide_sorted w.val.property
  have hv : ∀ u : U, Nat.card (touched u.val) = v := by
    rintro ⟨_,w,rfl⟩
    exact hP _ w.property
  choose E hE using fun u : U ↦ touched_order u.val (hv u)
  have hh := interleaving_description_bound U hu E hE
    (fun u ↦ slot_lengths u.val (E u)) (fun _ _ ↦ slot_bound _) (zeroSizes_off m)
  let g (w : P) : U := ⟨f w,w,rfl⟩
  have hi : Function.Injective g := fun _ _ h ↦
    Subtype.ext (wide_word_injective (congrArg Subtype.val h))
  let : Fintype (Slot (zeroSizes m)) := Fintype.ofEquiv _ (zeroSlots m)
  have he := (Nat.card_le_card_of_injective g hi).trans hh
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using he

#print axioms touched_order
#print axioms wide_word_injective
#print axioms description_bound
end
end KiwiLean.P6b.Exact
