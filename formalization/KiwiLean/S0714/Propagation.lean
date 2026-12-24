module

public import KiwiLean.S0714.Sign

@[expose] public section

namespace KiwiLean.S0714

open Elem Finset

noncomputable section

def PlusAt (d : ℕ) (hd : 0 < d)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (γ : Fin (d + 1)) (s : Extended d) : Prop :=
  Request.color r hr (plusRequestAt d hd r hr s) = γ

def IsPlus (d : ℕ) (hd : 0 < d)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (γ : Fin (d + 1)) (w : Fin d → Fin (gridM d)) : Prop :=
  PlusAt d hd r hr γ (interiorIndex d w)

theorem minus_gamma_of_not_plus (d : ℕ) (hd : 0 < d)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (w : Fin d → Fin (gridM d)) (γ : Fin (d + 1))
    (hγ : ∀ i, selectedColor d r hr i ≠ γ) (h : ¬IsPlus d hd r hr γ w) :
    Request.color r hr (minusRequest d hd r hr w) = γ :=
  (plus_or_minus_gamma d hd r hr w γ hγ).resolve_left h

theorem minus_color_ne_gamma_of_plus (d : ℕ) (hd : 0 < d)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (w : Fin d → Fin (gridM d)) (γ : Fin (d + 1))
    (hp : IsPlus d hd r hr γ w) : Request.color r hr (minusRequest d hd r hr w) ≠ γ := by
  intro hm
  have hne := Request.color_ne_of_conflict r hr (plusMinusConflict d hd r hr w)
  apply hne
  exact hp.trans hm.symm

theorem exists_minus_color_of_plus (d : ℕ) (hd : 0 < d)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (w : Fin d → Fin (gridM d)) (γ : Fin (d + 1))
    (hγ : ∀ i, selectedColor d r hr i ≠ γ) (hp : IsPlus d hd r hr γ w) :
    ∃ i, Request.color r hr (minusRequest d hd r hr w) = selectedColor d r hr i :=
  (eq_spare_or_exists_selected (selectedColor d r hr)
    (fun _ _ h => selectedColor_ne d r hr h) γ hγ hd _).resolve_left
      (minus_color_ne_gamma_of_plus d hd r hr w γ hp)

theorem exists_plus_color_of_not_plus (d : ℕ) (hd : 0 < d)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (w : Fin d → Fin (gridM d)) (γ : Fin (d + 1))
    (hγ : ∀ i, selectedColor d r hr i ≠ γ) (hp : ¬IsPlus d hd r hr γ w) :
    ∃ i, Request.color r hr (plusRequest d hd r hr w) = selectedColor d r hr i :=
  (eq_spare_or_exists_selected (selectedColor d r hr)
    (fun _ _ h => selectedColor_ne d r hr h) γ hγ hd _).resolve_left hp

theorem lower_gamma_of_plus (d : ℕ) (hd : 0 < d)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (w : Fin d → Fin (gridM d)) (γ : Fin (d + 1))
    (hγ : ∀ i, selectedColor d r hr i ≠ γ) (i : Fin d)
    (hi : Request.color r hr (minusRequest d hd r hr w) = selectedColor d r hr i)
    (t : ℤ) (ht : 0 < t) (h : Valid d (shiftB d (interiorIndex d w) i t)) :
    Request.color r hr (lowerRequest d r hr w i t ht h) = γ := by
  rcases lower_color_eq d r hr γ hγ w i t ht h with hcolor | hcolor
  · exact hcolor
  · exfalso
    have hne := Request.color_ne_of_conflict r hr (minusConflict_lower d hd r hr w i t ht h)
    apply hne
    rw [hi, hcolor]

theorem upper_gamma_of_not_plus (d : ℕ) (hd : 0 < d)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (w : Fin d → Fin (gridM d)) (γ : Fin (d + 1))
    (hγ : ∀ i, selectedColor d r hr i ≠ γ) (i : Fin d)
    (hi : Request.color r hr (plusRequest d hd r hr w) = selectedColor d r hr i)
    (t : ℤ) (ht : 0 < t) (h : Valid d (shiftA d (interiorIndex d w) i t)) :
    Request.color r hr (upperRequest d r hr w i t ht h) = γ := by
  rcases upper_color_eq d r hr γ hγ w i t ht h with hcolor | hcolor
  · exact hcolor
  · exfalso
    have hne := Request.color_ne_of_conflict r hr (plusConflict_upper d hd r hr w i t ht h)
    apply hne
    rw [hi, hcolor]

def interiorOfValid (d : ℕ) (s : Fin d → ℤ) (h : InteriorValid d s) : Fin d → Fin (gridM d) :=
  fun j => ⟨(s j).toNat - 1, by have := h j; omega⟩

theorem interiorIndex_interiorOfValid (d : ℕ) (s : Fin d → ℤ) (h : InteriorValid d s) :
    interiorIndex d (interiorOfValid d s h) = ofInt d s h.valid := by
  funext j
  apply Fin.ext
  have := h j
  simp [interiorIndex, interiorOfValid, ofInt]
  omega

theorem not_isPlus_endpoint_of_plus (d : ℕ) (hd : 0 < d)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (w : Fin d → Fin (gridM d)) (γ : Fin (d + 1))
    (hγ : ∀ i, selectedColor d r hr i ≠ γ) (_hp : IsPlus d hd r hr γ w) (i : Fin d)
    (hi : Request.color r hr (minusRequest d hd r hr w) = selectedColor d r hr i)
    (t : ℤ) (ht : 0 < t) (h : InteriorValid d (shiftB d (interiorIndex d w) i t)) :
    ¬IsPlus d hd r hr γ (interiorOfValid d _ h) := by
  intro hend
  have hL := lower_gamma_of_plus d hd r hr w γ hγ i hi t ht h.valid
  have hconf := Request.color_ne_of_conflict r hr (lowerConflict_plusAt d hd r hr w i t ht h.valid)
  have hend' : Request.color r hr (plusRequestAt d hd r hr (ofInt d _ h.valid)) = γ := by
    simpa only [IsPlus, PlusAt, interiorIndex_interiorOfValid] using hend
  exact hconf (hL.trans hend'.symm)

theorem isPlus_endpoint_of_not_plus (d : ℕ) (hd : 0 < d)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (w : Fin d → Fin (gridM d)) (γ : Fin (d + 1))
    (hγ : ∀ i, selectedColor d r hr i ≠ γ) (_hp : ¬IsPlus d hd r hr γ w) (i : Fin d)
    (hi : Request.color r hr (plusRequest d hd r hr w) = selectedColor d r hr i)
    (t : ℤ) (ht : 0 < t) (h : InteriorValid d (shiftA d (interiorIndex d w) i t)) :
    IsPlus d hd r hr γ (interiorOfValid d _ h) := by
  by_contra hend
  have hU := upper_gamma_of_not_plus d hd r hr w γ hγ i hi t ht h.valid
  have hconf := Request.color_ne_of_conflict r hr (upperConflict_minusAt d hd r hr w i t ht h)
  have hminus : Request.color r hr (minusRequest d hd r hr (interiorOfValid d _ h)) = γ :=
    (plus_or_minus_gamma d hd r hr (interiorOfValid d _ h) γ hγ).resolve_left hend
  have hminus' : Request.color r hr
      (minusRequestAt d r hr (ofInt d _ h.valid)
        (selectedPoint_ne_bottom_of_pos d hd r hr (ofInt d _ h.valid)
          (fun j => InteriorValid.ofInt_pos d h j))) = γ := by
    simpa only [minusRequest, interiorIndex_interiorOfValid] using hminus
  exact hconf (hU.trans hminus'.symm)

end

end KiwiLean.S0714
