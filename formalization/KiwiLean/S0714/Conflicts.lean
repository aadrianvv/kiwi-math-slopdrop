module

public import KiwiLean.S0714.Interior

@[expose] public section

namespace KiwiLean.S0714

open Elem Finset

noncomputable section

def selectedRequest (d : ℕ) (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (j : Fin d) (s : Fin (gridM d + 2)) :
    Request (Elem (Grid d (gridN d))) where
  pair := thresholdRequest d j (selectedThreshold d r hr j s)
  not_reverse := thresholdRequest_not_reverse d j _

theorem selectedRequest_color (d : ℕ)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (j : Fin d) (s : Fin (gridM d + 2)) :
    Request.color r hr (selectedRequest d r hr j s) = selectedColor d r hr j := by
  exact selectedThreshold_color d r hr j s

def upperRequest (d : ℕ) (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (w : Fin d → Fin (gridM d)) (i : Fin d) (t : ℤ)
    (ht : 0 < t) (h : Valid d (shiftA d (interiorIndex d w) i t)) :
    Request (Elem (Grid d (gridN d))) where
  pair := (z (interiorPoint d r hr w), x (pointA d r hr w i t h))
  not_reverse := by
    change ¬pointA d r hr w i t h ≤ interiorPoint d r hr w
    rw [pointA, interiorPoint, selectedPoint_le_iff, ofInt_le_extended_iff]
    intro hle
    have hi := hle i
    simp [shiftA, interiorIndex] at hi
    omega

def lowerRequest (d : ℕ) (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (w : Fin d → Fin (gridM d)) (i : Fin d) (t : ℤ)
    (ht : 0 < t) (h : Valid d (shiftB d (interiorIndex d w) i t)) :
    Request (Elem (Grid d (gridN d))) where
  pair := (z (pointB d r hr w i t h), x (interiorPoint d r hr w))
  not_reverse := by
    change ¬interiorPoint d r hr w ≤ pointB d r hr w i t h
    rw [interiorPoint, pointB, selectedPoint_le_iff, extended_le_ofInt_iff]
    intro hle
    have hi := hle i
    simp [shiftB, interiorIndex] at hi
    omega

def plusRequestAt (d : ℕ) (hd : 0 < d)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (s : Extended d) : Request (Elem (Grid d (gridN d))) where
  pair := (z (gridTop d), y (selectedPoint d r hr s))
  not_reverse := selectedPoint_ne_top d hd r hr s

def minusRequestAt (d : ℕ) (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (s : Extended d)
    (hs : selectedPoint d r hr s ≠ gridBottom d) : Request (Elem (Grid d (gridN d))) where
  pair := (y (selectedPoint d r hr s), x (gridBottom d))
  not_reverse := fun h => hs h.symm

def plusRequest (d : ℕ) (hd : 0 < d)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (w : Fin d → Fin (gridM d)) :
    Request (Elem (Grid d (gridN d))) :=
  plusRequestAt d hd r hr (interiorIndex d w)

def minusRequest (d : ℕ) (hd : 0 < d)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (w : Fin d → Fin (gridM d)) :
    Request (Elem (Grid d (gridN d))) :=
  minusRequestAt d r hr (interiorIndex d w) (interiorPoint_ne_bottom d hd r hr w)

theorem plusMinusConflict (d : ℕ) (hd : 0 < d)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (w : Fin d → Fin (gridM d)) :
    Conflict (plusRequest d hd r hr w).pair (minusRequest d hd r hr w).pair := by
  change y (interiorPoint d r hr w) ≤ y (interiorPoint d r hr w) ∧
    x (gridBottom d) ≤ z (gridTop d)
  exact ⟨rfl, bottom_le_grid d _⟩

theorem plusConflict_upper (d : ℕ) (hd : 0 < d)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (w : Fin d → Fin (gridM d)) (i : Fin d) (t : ℤ)
    (ht : 0 < t) (h : Valid d (shiftA d (interiorIndex d w) i t)) :
    Conflict (plusRequest d hd r hr w).pair (upperRequest d r hr w i t ht h).pair := by
  change y (interiorPoint d r hr w) ≤ z (interiorPoint d r hr w) ∧
    x (pointA d r hr w i t h) ≤ z (gridTop d)
  exact ⟨rfl, grid_le_top d _⟩

theorem minusConflict_lower (d : ℕ) (hd : 0 < d)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (w : Fin d → Fin (gridM d)) (i : Fin d) (t : ℤ)
    (ht : 0 < t) (h : Valid d (shiftB d (interiorIndex d w) i t)) :
    Conflict (minusRequest d hd r hr w).pair (lowerRequest d r hr w i t ht h).pair := by
  change x (gridBottom d) ≤ z (pointB d r hr w i t h) ∧
    x (interiorPoint d r hr w) ≤ y (interiorPoint d r hr w)
  exact ⟨bottom_le_grid d _, rfl⟩

theorem upperConflict_selected (d : ℕ)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) {w : Fin d → Fin (gridM d)} {i j : Fin d} (hij : j ≠ i)
    (t : ℤ) (ht : 0 < t) (h : Valid d (shiftA d (interiorIndex d w) i t)) :
    Conflict (upperRequest d r hr w i t ht h).pair
      (selectedRequest d r hr j (predInterior d w j)).pair := by
  change pointA d r hr w i t h ≤ selectedB d r hr j (predInterior d w j) ∧
    selectedA d r hr j (predInterior d w j) ≤ interiorPoint d r hr w
  exact ⟨pointA_le_selectedB_pred d r hr hij ht h,
    selectedA_pred_le_interiorPoint d r hr w j⟩

theorem lowerConflict_selected (d : ℕ)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) {w : Fin d → Fin (gridM d)} {i j : Fin d} (hij : j ≠ i)
    (t : ℤ) (ht : 0 < t) (h : Valid d (shiftB d (interiorIndex d w) i t)) :
    Conflict (lowerRequest d r hr w i t ht h).pair
      (selectedRequest d r hr j (interiorIndex d w j)).pair := by
  change interiorPoint d r hr w ≤ selectedB d r hr j (interiorIndex d w j) ∧
    selectedA d r hr j (interiorIndex d w j) ≤ pointB d r hr w i t h
  exact ⟨interiorPoint_le_selectedB_current d r hr w j,
    selectedA_current_le_pointB d r hr hij ht h⟩

theorem upperConflict_lower (d : ℕ)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) {w : Fin d → Fin (gridM d)} {i j : Fin d} (hij : i ≠ j)
    (t : ℤ) (ht : 0 < t) (ha : Valid d (shiftA d (interiorIndex d w) i t))
    (hb : Valid d (shiftB d (interiorIndex d w) j t)) :
    Conflict (upperRequest d r hr w i t ht ha).pair
      (lowerRequest d r hr w j t ht hb).pair := by
  change pointA d r hr w i t ha ≤ pointB d r hr w j t hb ∧
    interiorPoint d r hr w ≤ interiorPoint d r hr w
  constructor
  · rw [pointA, pointB, selectedPoint_ofInt_le_iff]
    intro k
    by_cases hki : k = i
    · subst k
      simp [shiftA, shiftB, hij]
    · by_cases hkj : k = j
      · subst k
        simp [shiftA, shiftB, hki]
      · simp [shiftA, shiftB, hki, hkj]
        omega
  · exact le_rfl

theorem lowerConflict_plusAt (d : ℕ) (hd : 0 < d)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (w : Fin d → Fin (gridM d)) (i : Fin d) (t : ℤ)
    (ht : 0 < t) (h : Valid d (shiftB d (interiorIndex d w) i t)) :
    Conflict (lowerRequest d r hr w i t ht h).pair
      (plusRequestAt d hd r hr (ofInt d _ h)).pair := by
  change x (interiorPoint d r hr w) ≤ z (gridTop d) ∧
    y (pointB d r hr w i t h) ≤ z (pointB d r hr w i t h)
  exact ⟨grid_le_top d _, rfl⟩

theorem selectedPoint_ne_bottom_of_pos (d : ℕ) (hd : 0 < d)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (s : Extended d) (hs : ∀ i, 0 < (s i).val) :
    selectedPoint d r hr s ≠ gridBottom d := by
  intro h
  let i : Fin d := ⟨0, hd⟩
  have hidx : selectedZero d < s i := by
    apply Fin.lt_def.mpr
    simpa [selectedZero] using hs i
  have hlt := selectedThreshold_strictMono d r hr i hidx
  have hi := congrArg (fun q : Grid d (gridN d) => (q i).val) h
  simp [selectedPoint, gridBottom] at hi
  omega

def InteriorValid (d : ℕ) (s : Fin d → ℤ) : Prop :=
  ∀ j, 1 ≤ s j ∧ s j ≤ gridM d

theorem InteriorValid.valid (d : ℕ) {s : Fin d → ℤ} (h : InteriorValid d s) : Valid d s := by
  intro j
  have := h j
  omega

theorem InteriorValid.ofInt_pos (d : ℕ) {s : Fin d → ℤ} (h : InteriorValid d s) (j : Fin d) :
    0 < (ofInt d s h.valid j).val := by
  have := h j
  simp only [ofInt]
  omega

theorem upperConflict_minusAt (d : ℕ) (hd : 0 < d)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (w : Fin d → Fin (gridM d)) (i : Fin d) (t : ℤ)
    (ht : 0 < t) (h : InteriorValid d (shiftA d (interiorIndex d w) i t)) :
    Conflict (upperRequest d r hr w i t ht h.valid).pair
      (minusRequestAt d r hr (ofInt d _ h.valid)
        (selectedPoint_ne_bottom_of_pos d hd r hr (ofInt d _ h.valid)
          (fun j => InteriorValid.ofInt_pos d h j))).pair := by
  change x (pointA d r hr w i t h.valid) ≤ y (pointA d r hr w i t h.valid) ∧
    x (gridBottom d) ≤ z (interiorPoint d r hr w)
  exact ⟨rfl, bottom_le_grid d _⟩

theorem valid_shiftA_one (d : ℕ) (w : Fin d → Fin (gridM d)) (i : Fin d) :
    Valid d (shiftA d (interiorIndex d w) i 1) := by
  intro j
  have hj := (w j).isLt
  by_cases hji : j = i <;> simp [shiftA, interiorIndex, hji] at * <;> omega

theorem valid_shiftB_one (d : ℕ) (w : Fin d → Fin (gridM d)) (i : Fin d) :
    Valid d (shiftB d (interiorIndex d w) i 1) := by
  intro j
  have hj := (w j).isLt
  by_cases hji : j = i <;> simp [shiftB, interiorIndex, hji] at * <;> omega

end

end KiwiLean.S0714
