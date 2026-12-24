module

public import KiwiLean.S0714.Conflicts

@[expose] public section

namespace KiwiLean.S0714

open Elem Finset

noncomputable section

theorem upper_color_eq (d : ℕ)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (γ : Fin (d + 1))
    (hγ : ∀ i, selectedColor d r hr i ≠ γ) (w : Fin d → Fin (gridM d))
    (i : Fin d) (t : ℤ) (ht : 0 < t) (h : Valid d (shiftA d (interiorIndex d w) i t)) :
    Request.color r hr (upperRequest d r hr w i t ht h) = γ ∨
      Request.color r hr (upperRequest d r hr w i t ht h) = selectedColor d r hr i := by
  apply eq_spare_or_selected (selectedColor d r hr) (fun _ _ h => selectedColor_ne d r hr h) γ hγ i
  intro j hj
  have hne := Request.color_ne_of_conflict r hr (upperConflict_selected d r hr hj t ht h)
  simpa only [selectedRequest_color] using hne

theorem lower_color_eq (d : ℕ)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (γ : Fin (d + 1))
    (hγ : ∀ i, selectedColor d r hr i ≠ γ) (w : Fin d → Fin (gridM d))
    (i : Fin d) (t : ℤ) (ht : 0 < t) (h : Valid d (shiftB d (interiorIndex d w) i t)) :
    Request.color r hr (lowerRequest d r hr w i t ht h) = γ ∨
      Request.color r hr (lowerRequest d r hr w i t ht h) = selectedColor d r hr i := by
  apply eq_spare_or_selected (selectedColor d r hr) (fun _ _ h => selectedColor_ne d r hr h) γ hγ i
  intro j hj
  have hne := Request.color_ne_of_conflict r hr (lowerConflict_selected d r hr hj t ht h)
  simpa only [selectedRequest_color] using hne

theorem plus_or_minus_gamma (d : ℕ) (hd : 0 < d)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (w : Fin d → Fin (gridM d)) (γ : Fin (d + 1))
    (hγ : ∀ i, selectedColor d r hr i ≠ γ) :
    Request.color r hr (plusRequest d hd r hr w) = γ ∨
      Request.color r hr (minusRequest d hd r hr w) = γ := by
  by_cases hp : Request.color r hr (plusRequest d hd r hr w) = γ
  · exact Or.inl hp
  by_cases hm : Request.color r hr (minusRequest d hd r hr w) = γ
  · exact Or.inr hm
  exfalso
  obtain ⟨i, hi⟩ := (eq_spare_or_exists_selected (selectedColor d r hr)
    (fun _ _ h => selectedColor_ne d r hr h) γ hγ hd _).resolve_left hp
  obtain ⟨j, hj⟩ := (eq_spare_or_exists_selected (selectedColor d r hr)
    (fun _ _ h => selectedColor_ne d r hr h) γ hγ hd _).resolve_left hm
  have hconf := Request.color_ne_of_conflict r hr (plusMinusConflict d hd r hr w)
  have hij : i ≠ j := by
    intro h
    subst j
    apply hconf
    rw [hi, hj]
  have ht : (0 : ℤ) < 1 := by norm_num
  have ha := valid_shiftA_one d w i
  have hb := valid_shiftB_one d w j
  have hu := upper_color_eq d r hr γ hγ w i 1 ht ha
  have hl := lower_color_eq d r hr γ hγ w j 1 ht hb
  have hup := Request.color_ne_of_conflict r hr (plusConflict_upper d hd r hr w i 1 ht ha)
  have hlow := Request.color_ne_of_conflict r hr (minusConflict_lower d hd r hr w j 1 ht hb)
  have huγ : Request.color r hr (upperRequest d r hr w i 1 ht ha) = γ := by
    rcases hu with hu | hu
    · exact hu
    · exfalso
      apply hup
      rw [hi, hu]
  have hlγ : Request.color r hr (lowerRequest d r hr w j 1 ht hb) = γ := by
    rcases hl with hl | hl
    · exact hl
    · exfalso
      apply hlow
      rw [hj, hl]
  have hul := Request.color_ne_of_conflict r hr (upperConflict_lower d r hr hij 1 ht ha hb)
  exact hul (huγ.trans hlγ.symm)

end

end KiwiLean.S0714
