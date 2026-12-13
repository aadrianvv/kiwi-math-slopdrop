import KiwiLean.P6b.ExactCompatible
import KiwiLean.P6b.ExactDescriptionBound
import KiwiLean.P6b.ExactNonstarLabels

/-! The finite touched-slot family for an actual interleaving. Each
touched position maps injectively to a physical omission endpoint
under every legal assignment. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6b.ExactWordInversion Finset
open scoped Classical
noncomputable section

variable {k n : ℕ} {m : Fin k → ℕ}

def touchedBlocks (w : Interleaving m n) : Finset (Blocks m) :=
  univ.filter (fun x ↦ zeroSlots m x ∈ touched (wide (sorted w.property)))

def touchedPart (w : Interleaving m n) (i : Fin k) : Finset (Fin (m i)) :=
  univ.filter (fun j ↦ (⟨i,j⟩ : Blocks m) ∈ touchedBlocks w)

theorem mem_touchedBlocks (w : Interleaving m n) (x : Blocks m) :
    x ∈ touchedBlocks w ↔ zeroSlots m x ∈ touched (wide (sorted w.property)) := by
  simp only [touchedBlocks,mem_filter,mem_univ,true_and]

theorem mem_touchedPart (w : Interleaving m n) (i : Fin k) (j : Fin (m i)) :
    j ∈ touchedPart w i ↔ (⟨i,j⟩ : Blocks m) ∈ touchedBlocks w := by
  simp only [touchedPart,mem_filter,mem_univ,true_and]

theorem touchedBlocks_card (w : Interleaving m n) : (touchedBlocks w).card = touchedCount w := by
  let e : ↥(touchedBlocks w) ≃ touched (wide (sorted w.property)) :=
    Equiv.subtypeEquiv (zeroSlots m) (mem_touchedBlocks w)
  have he := Nat.card_congr e
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at he
  exact he

theorem touchedPart_sum (w : Interleaving m n) :
    ∑ i, (touchedPart w i).card = touchedCount w := by
  rw [← touchedBlocks_card]
  calc
    _ = ∑ x : Blocks m, if x ∈ touchedBlocks w then (1:ℕ) else 0 := by
      rw [Fintype.sum_sigma]
      simp only [touchedPart,card_filter]
    _ = _ := by simp

theorem touchedPart_le (w : Interleaving m n) (i : Fin k) :
    (touchedPart w i).card ≤ touchedCount w := by
  rw [← touchedPart_sum]
  exact single_le_sum (f := fun i ↦ (touchedPart w i).card) (fun _ _ ↦ Nat.zero_le _)
    (mem_univ _)

variable {V : Type} [Fintype V] [PartialOrder V] {e : Blocks m ≃ V}
    {w : Interleaving m (Fintype.card V)} {σ : Within m}

theorem touched_endpoint (hs : ∀ x y, e x < e y → x.1 < y.1) (h : Compatible e w σ)
    (x : Blocks m) (hx : x ∈ touchedBlocks w) :
    assign σ x ∈ endpoints (omissions e) := by
  have hh := (compatible_wide_iff hs).mp h
  rcases (mem_touchedBlocks w x).mp hx with ⟨y,hy⟩|⟨y,hy⟩
  · have he := hh _ _ hy
    rw [Equiv.symm_apply_apply] at he
    exact mem_union_right _ (mem_image.mpr ⟨_,he,rfl⟩)
  · have he := hh _ _ hy
    rw [Equiv.symm_apply_apply] at he
    exact mem_union_left _ (mem_image.mpr ⟨_,he,rfl⟩)

theorem touchedCount_le (hs : ∀ x y, e x < e y → x.1 < y.1)
    (hw : (assignments e w).Nonempty) : touchedCount w ≤ 2*(omissions e).card := by
  obtain ⟨σ,hσ⟩ := hw
  rw [← touchedBlocks_card]
  exact (card_le_card_of_injOn (assign σ) (touched_endpoint hs (mem_assignments.mp hσ))
    (assign σ).injective.injOn).trans (endpoints_card _)

#print axioms touchedPart_sum
#print axioms touched_endpoint
#print axioms touchedCount_le
end
end KiwiLean.P6b.Exact
