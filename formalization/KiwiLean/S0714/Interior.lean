module

public import KiwiLean.S0714.Threshold

@[expose] public section

namespace KiwiLean.S0714

open Elem Finset

noncomputable section

abbrev Extended (d : ℕ) := Fin d → Fin (gridM d + 2)

def Valid (d : ℕ) (s : Fin d → ℤ) : Prop :=
  ∀ j, 0 ≤ s j ∧ s j ≤ gridM d + 1

def ofInt (d : ℕ) (s : Fin d → ℤ) (h : Valid d s) : Extended d :=
  fun j => ⟨(s j).toNat, by have := h j; omega⟩

@[simp] theorem ofInt_val (d : ℕ) (s : Fin d → ℤ) (h : Valid d s) (j : Fin d) :
    (ofInt d s h j).val = (s j).toNat := rfl

theorem ofInt_val_int (d : ℕ) (s : Fin d → ℤ) (h : Valid d s) (j : Fin d) :
    ((ofInt d s h j).val : ℤ) = s j := by
  have hj := h j
  simp only [ofInt]
  omega

theorem ofInt_le_extended_iff (d : ℕ) (s : Fin d → ℤ) (h : Valid d s) (t : Extended d) :
    ofInt d s h ≤ t ↔ ∀ j, s j ≤ (t j).val := by
  constructor
  · intro hle j
    have hi := hle j
    have hi' : ((ofInt d s h j).val : ℤ) ≤ (t j).val := by exact_mod_cast hi
    rw [ofInt_val_int] at hi'
    exact hi'
  · intro hle j
    have hj := hle j
    have hs := h j
    have ht := (t j).isLt
    simp only [ofInt, Fin.le_def]
    omega

theorem extended_le_ofInt_iff (d : ℕ) (s : Extended d) (t : Fin d → ℤ) (h : Valid d t) :
    s ≤ ofInt d t h ↔ ∀ j, (s j).val ≤ t j := by
  constructor
  · intro hle j
    have hi := hle j
    have hi' : (s j).val ≤ ((ofInt d t h j).val : ℤ) := by exact_mod_cast hi
    rw [ofInt_val_int] at hi'
    exact hi'
  · intro hle j
    have hj := hle j
    have hs := (s j).isLt
    have ht := h j
    simp only [ofInt, Fin.le_def]
    omega

theorem ofInt_le_ofInt_iff (d : ℕ) (s t : Fin d → ℤ) (hs : Valid d s) (ht : Valid d t) :
    ofInt d s hs ≤ ofInt d t ht ↔ ∀ j, s j ≤ t j := by
  constructor
  · intro hle j
    have hi := hle j
    have hi' : ((ofInt d s hs j).val : ℤ) ≤ ((ofInt d t ht j).val : ℤ) := by
      exact_mod_cast hi
    rw [ofInt_val_int, ofInt_val_int] at hi'
    exact hi'
  · intro hle j
    have hj := hle j
    have hs' := hs j
    have ht' := ht j
    simp only [ofInt, Fin.le_def]
    omega

def interiorIndex (d : ℕ) (w : Fin d → Fin (gridM d)) : Extended d :=
  fun i => ⟨(w i).val + 1, by have := (w i).isLt; omega⟩

@[simp] theorem interiorIndex_val (d : ℕ) (w : Fin d → Fin (gridM d)) (i : Fin d) :
    (interiorIndex d w i).val = (w i).val + 1 := rfl

theorem interiorIndex_val_int (d : ℕ) (w : Fin d → Fin (gridM d)) (i : Fin d) :
    ((interiorIndex d w i).val : ℤ) = (w i).val + 1 := by
  simp

def selectedPoint (d : ℕ) (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (s : Extended d) : Grid d (gridN d) :=
  fun i => Fin.castLE (Nat.sub_le _ _) (selectedThreshold d r hr i (s i))

theorem selectedPoint_le_iff (d : ℕ)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) {s t : Extended d} :
    selectedPoint d r hr s ≤ selectedPoint d r hr t ↔ s ≤ t := by
  constructor
  · intro h j
    by_contra! hji
    have hlt := selectedThreshold_strictMono d r hr j hji
    exact (not_le_of_gt hlt) (h j)
  · intro h j
    exact (selectedThreshold_strictMono d r hr j).monotone (h j)

theorem selectedPoint_ofInt_le_iff (d : ℕ)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) {s t : Fin d → ℤ} (hs : Valid d s) (ht : Valid d t) :
    selectedPoint d r hr (ofInt d s hs) ≤ selectedPoint d r hr (ofInt d t ht) ↔
      ∀ j, s j ≤ t j :=
  (selectedPoint_le_iff d r hr).trans (ofInt_le_ofInt_iff d s t hs ht)

def gridBottom (d : ℕ) : Grid d (gridN d) :=
  fun _ => ⟨0, gridN_pos d⟩

def gridTop (d : ℕ) : Grid d (gridN d) :=
  fun _ => ⟨gridN d - 1, by have := gridN_pos d; omega⟩

theorem bottom_le_grid (d : ℕ) (w : Grid d (gridN d)) : gridBottom d ≤ w := by
  intro i
  simp [gridBottom, Fin.le_def]

theorem grid_le_top (d : ℕ) (w : Grid d (gridN d)) : w ≤ gridTop d := by
  intro i
  have := (w i).isLt
  simp [gridTop, Fin.le_def]
  omega

def interiorPoint (d : ℕ) (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (w : Fin d → Fin (gridM d)) : Grid d (gridN d) :=
  selectedPoint d r hr (interiorIndex d w)

theorem selectedPoint_ne_top (d : ℕ) (hd : 0 < d)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (s : Extended d) : selectedPoint d r hr s ≠ gridTop d := by
  intro h
  let i : Fin d := ⟨0, hd⟩
  have hi := congrArg (fun q : Grid d (gridN d) => (q i).val) h
  have hlt := (selectedThreshold d r hr i (s i)).isLt
  simp [selectedPoint, gridTop] at hi
  omega

theorem interiorPoint_ne_top (d : ℕ) (hd : 0 < d)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (w : Fin d → Fin (gridM d)) :
    interiorPoint d r hr w ≠ gridTop d :=
  selectedPoint_ne_top d hd r hr _

theorem interiorPoint_ne_bottom (d : ℕ) (hd : 0 < d)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (w : Fin d → Fin (gridM d)) :
    interiorPoint d r hr w ≠ gridBottom d := by
  intro h
  let i : Fin d := ⟨0, hd⟩
  have hidx : selectedZero d < interiorIndex d w i := by
    simp [selectedZero, interiorIndex, Fin.lt_def]
  have hlt := selectedThreshold_strictMono d r hr i hidx
  have hi := congrArg (fun q : Grid d (gridN d) => (q i).val) h
  simp [interiorPoint, selectedPoint, gridBottom] at hi
  omega

def selectedA (d : ℕ) (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (j : Fin d) (s : Fin (gridM d + 2)) : Grid d (gridN d) :=
  thresholdA d j (selectedThreshold d r hr j s)

def selectedB (d : ℕ) (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (j : Fin d) (s : Fin (gridM d + 2)) : Grid d (gridN d) :=
  thresholdB d j (selectedThreshold d r hr j s)

theorem selectedA_le_selectedPoint_of_lt (d : ℕ)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) {j : Fin d} {s : Fin (gridM d + 2)} {t : Extended d}
    (h : s < t j) : selectedA d r hr j s ≤ selectedPoint d r hr t := by
  intro k
  by_cases hk : k = j
  · subst k
    have hlt := selectedThreshold_strictMono d r hr j h
    simp [selectedA, selectedPoint, thresholdA, Fin.le_def]
    omega
  · simp [selectedA, thresholdA, hk]
    change 0 ≤ (selectedPoint d r hr t k).val
    exact Nat.zero_le _

theorem selectedPoint_le_selectedB_of_le (d : ℕ)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) {j : Fin d} {s : Extended d} {t : Fin (gridM d + 2)}
    (h : s j ≤ t) : selectedPoint d r hr s ≤ selectedB d r hr j t := by
  intro k
  by_cases hk : k = j
  · subst k
    have hle := (selectedThreshold_strictMono d r hr j).monotone h
    simp only [selectedB, selectedPoint, thresholdB, ↓reduceIte]
    exact Fin.le_def.mpr (Fin.le_def.mp hle)
  · simp [selectedB, thresholdB, hk]
    change (selectedPoint d r hr s k).val ≤ gridN d - 1
    have := (selectedPoint d r hr s k).isLt
    omega

def shiftA (d : ℕ) (s : Extended d) (i : Fin d) (t : ℤ) : Fin d → ℤ :=
  fun j => if j = i then (s j).val + t else (s j).val - t

def shiftB (d : ℕ) (s : Extended d) (i : Fin d) (t : ℤ) : Fin d → ℤ :=
  fun j => if j = i then (s j).val - t else (s j).val + t

def pointA (d : ℕ) (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (w : Fin d → Fin (gridM d)) (i : Fin d) (t : ℤ)
    (h : Valid d (shiftA d (interiorIndex d w) i t)) : Grid d (gridN d) :=
  selectedPoint d r hr (ofInt d _ h)

def pointB (d : ℕ) (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (w : Fin d → Fin (gridM d)) (i : Fin d) (t : ℤ)
    (h : Valid d (shiftB d (interiorIndex d w) i t)) : Grid d (gridN d) :=
  selectedPoint d r hr (ofInt d _ h)

def predInterior (d : ℕ) (w : Fin d → Fin (gridM d)) (j : Fin d) : Fin (gridM d + 2) :=
  ⟨(interiorIndex d w j).val - 1, by have := (interiorIndex d w j).isLt; omega⟩

@[simp] theorem predInterior_val (d : ℕ) (w : Fin d → Fin (gridM d)) (j : Fin d) :
    (predInterior d w j).val = (interiorIndex d w j).val - 1 := rfl

theorem predInterior_lt (d : ℕ) (w : Fin d → Fin (gridM d)) (j : Fin d) :
    predInterior d w j < interiorIndex d w j := by
  simp [predInterior, interiorIndex, Fin.lt_def]

theorem pointA_le_selectedB_pred (d : ℕ)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) {w : Fin d → Fin (gridM d)} {i j : Fin d} (hij : j ≠ i) {t : ℤ}
    (ht : 0 < t) (h : Valid d (shiftA d (interiorIndex d w) i t)) :
    pointA d r hr w i t h ≤ selectedB d r hr j (predInterior d w j) := by
  apply selectedPoint_le_selectedB_of_le
  have hj := h j
  simp only [ofInt, predInterior, Fin.le_def]
  simp [shiftA, interiorIndex, hij] at *
  omega

theorem selectedA_pred_le_interiorPoint (d : ℕ)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (w : Fin d → Fin (gridM d)) (j : Fin d) :
    selectedA d r hr j (predInterior d w j) ≤ interiorPoint d r hr w := by
  apply selectedA_le_selectedPoint_of_lt
  exact predInterior_lt d w j

theorem interiorPoint_le_selectedB_current (d : ℕ)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (w : Fin d → Fin (gridM d)) (j : Fin d) :
    interiorPoint d r hr w ≤ selectedB d r hr j (interiorIndex d w j) := by
  apply selectedPoint_le_selectedB_of_le
  exact le_rfl

theorem selectedA_current_le_pointB (d : ℕ)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) {w : Fin d → Fin (gridM d)} {i j : Fin d} (hij : j ≠ i) {t : ℤ}
    (ht : 0 < t) (h : Valid d (shiftB d (interiorIndex d w) i t)) :
    selectedA d r hr j (interiorIndex d w j) ≤ pointB d r hr w i t h := by
  apply selectedA_le_selectedPoint_of_lt
  have hj := h j
  simp only [ofInt, Fin.lt_def]
  simp [shiftB, interiorIndex, hij] at *
  omega

end

end KiwiLean.S0714
