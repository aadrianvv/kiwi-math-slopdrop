import KiwiLean.P6b.ShuffleMoments

/-! Factorial second-moment count for sampling without replacement. -/
namespace KiwiLean.P6b.TwoPart
open Finset
noncomputable section

variable {V : Type} [DecidableEq V]

def orderedPairs (C : Finset V) : Finset (V × V) :=
  (C ×ˢ C).filter (fun a ↦ a.1 ≠ a.2)

private theorem pairs_filter (C S : Finset V) :
    (orderedPairs C).filter (fun a ↦ a.1 ∈ S ∧ a.2 ∈ S) = orderedPairs (C ∩ S) := by
  ext a
  obtain ⟨x,y⟩ := a
  simp only [orderedPairs,mem_filter,mem_product,mem_inter]
  tauto

theorem orderedPairs_card (C : Finset V) :
    (orderedPairs C).card = C.card*(C.card-1) := by
  let e := Equiv.sigmaEquivProd V V
  have he : orderedPairs C = (C.sigma (fun i ↦ C.erase i)).map e.toEmbedding := by
    ext a
    obtain ⟨x,y⟩ := a
    constructor
    · intro h
      obtain ⟨hm,hne⟩ := mem_filter.mp h
      obtain ⟨hx,hy⟩ := mem_product.mp hm
      exact mem_map.mpr ⟨⟨x,y⟩,mem_sigma.mpr ⟨hx,mem_erase.mpr ⟨hne.symm,hy⟩⟩,rfl⟩
    · intro h
      obtain ⟨⟨v,w⟩,hv,he'⟩ := mem_map.mp h
      change (v,w) = (x,y) at he'
      cases he'
      obtain ⟨hv,hw⟩ := mem_sigma.mp hv
      obtain ⟨hne,hw⟩ := mem_erase.mp hw
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hv,hw⟩,hne.symm⟩
  rw [he,card_map,card_sigma]
  calc
    _ = ∑ _v ∈ C, (C.card-1) := sum_congr rfl fun v hv ↦ card_erase_of_mem hv
    _ = _ := by simp [smul_eq_mul]

open Classical in
theorem shuffle_second_count {A C : Finset V} (hC : C ⊆ A) {j : ℕ} (hj : 2 ≤ j) :
    ∑ S ∈ A.powersetCard j, (C ∩ S).card*((C ∩ S).card-1) =
      (C.card*(C.card-1)) * (A.card-2).choose (j-2) := by
  calc
    _ = ∑ S ∈ A.powersetCard j, ∑ a ∈ orderedPairs C,
        if a.1 ∈ S ∧ a.2 ∈ S then 1 else 0 := by
      apply sum_congr rfl
      intro S _
      rw [sum_boole,pairs_filter,orderedPairs_card]
      rfl
    _ = ∑ a ∈ orderedPairs C, ∑ S ∈ A.powersetCard j,
        if a.1 ∈ S ∧ a.2 ∈ S then 1 else 0 := sum_comm
    _ = _ := by
      trans ∑ _ ∈ orderedPairs C, (A.card-2).choose (j-2)
      · apply sum_congr rfl
        intro a ha
        obtain ⟨hm,hne⟩ := mem_filter.mp ha
        obtain ⟨hx,hy⟩ := mem_product.mp hm
        rw [sum_boole,shuffle_two_count A (hC hx) (hC hy) hne hj]
        rfl
      · simp [smul_eq_mul,orderedPairs_card]

#print axioms shuffle_second_count
end
end KiwiLean.P6b.TwoPart
