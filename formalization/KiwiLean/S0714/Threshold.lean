module

public import KiwiLean.S0714.Combinatorics
public import KiwiLean.S0714.Grid

@[expose] public section

namespace KiwiLean.S0714

open Elem Finset

def gridM (d : ℕ) : ℕ := 2 * d ^ 2 + 1

def gridN (d : ℕ) : ℕ := 4 * d ^ 2 + 7

theorem gridM_pos (d : ℕ) : 0 < gridM d := by
  unfold gridM
  omega

theorem gridN_pos (d : ℕ) : 0 < gridN d := by
  unfold gridN
  omega

theorem gridN_sub_one (d : ℕ) : gridN d - 1 = 2 * (gridM d + 2) := by
  unfold gridN gridM
  omega

def thresholdZero (d : ℕ) : Fin (gridN d - 1) :=
  ⟨0, by have := gridN_pos d; unfold gridN; omega⟩

def thresholdA (d : ℕ) (i : Fin d) (s : Fin (gridN d - 1)) : Grid d (gridN d) :=
  fun j => if j = i then
    ⟨s.val + 1, by have := s.isLt; unfold gridN at *; omega⟩
  else
    ⟨0, gridN_pos d⟩

def thresholdB (d : ℕ) (i : Fin d) (s : Fin (gridN d - 1)) : Grid d (gridN d) :=
  fun j => if j = i then
    ⟨s.val, by have := s.isLt; unfold gridN at *; omega⟩
  else
    ⟨gridN d - 1, by have := gridN_pos d; omega⟩

theorem thresholdA_le_thresholdB_iff (d : ℕ) (i : Fin d)
    (s t : Fin (gridN d - 1)) :
    thresholdA d i s ≤ thresholdB d i t ↔ s.val + 1 ≤ t.val := by
  constructor
  · intro h
    have hi := h i
    simpa [thresholdA, thresholdB, Fin.le_def] using hi
  · intro h j
    by_cases hji : j = i
    · subst j
      simpa [thresholdA, thresholdB, Fin.le_def] using h
    · simp [thresholdA, thresholdB, hji, Fin.le_def]

theorem thresholdA_le_thresholdB_of_ne {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    (s t : Fin (gridN d - 1)) : thresholdA d i s ≤ thresholdB d j t := by
  intro k
  by_cases hki : k = i
  · subst k
    simp [thresholdA, thresholdB, hij, Fin.le_def]
    have := s.isLt
    omega
  · by_cases hkj : k = j
    · subst k
      simp [thresholdA, thresholdB, hki, Fin.le_def]
    · simp [thresholdA, thresholdB, hki, hkj, Fin.le_def]

def thresholdRequest (d : ℕ) (i : Fin d) (s : Fin (gridN d - 1)) :
    Elem (Grid d (gridN d)) × Elem (Grid d (gridN d)) :=
  (z (thresholdB d i s), x (thresholdA d i s))

theorem thresholdRequest_not_reverse (d : ℕ) (i : Fin d) (s : Fin (gridN d - 1)) :
    ¬(thresholdRequest d i s).2 ≤ (thresholdRequest d i s).1 := by
  change ¬thresholdA d i s ≤ thresholdB d i s
  rw [thresholdA_le_thresholdB_iff]
  have := s.isLt
  omega

theorem thresholdConflict {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    (s t : Fin (gridN d - 1)) :
    Conflict (thresholdRequest d i s) (thresholdRequest d j t) := by
  change thresholdA d i s ≤ thresholdB d j t ∧ thresholdA d j t ≤ thresholdB d i s
  exact ⟨thresholdA_le_thresholdB_of_ne hij s t,
    thresholdA_le_thresholdB_of_ne (Ne.symm hij) t s⟩

noncomputable def thresholdColor {d k : ℕ} (r : Fin k → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (i : Fin d) (s : Fin (gridN d - 1)) : Fin k :=
  Classical.choose (exists_fulfillment hr (thresholdRequest_not_reverse d i s))

theorem thresholdColor_spec {d k : ℕ} (r : Fin k → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (i : Fin d) (s : Fin (gridN d - 1)) :
    (r (thresholdColor r hr i s)).lt (thresholdRequest d i s).1 (thresholdRequest d i s).2 :=
  Classical.choose_spec (exists_fulfillment hr (thresholdRequest_not_reverse d i s))

noncomputable def palette (d : ℕ) (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (i : Fin d) : Finset (Fin (d + 1)) :=
  univ.filter fun c => ∃ s, thresholdColor r hr i s = c

theorem palette_nonempty (d : ℕ) (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (i : Fin d) : (palette d r hr i).Nonempty := by
  refine ⟨thresholdColor r hr i (thresholdZero d), ?_⟩
  simp [palette]

theorem palette_disjoint (d : ℕ) (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) {i j : Fin d} (hij : i ≠ j) :
    Disjoint (palette d r hr i) (palette d r hr j) := by
  rw [Finset.disjoint_left]
  intro c hci hcj
  simp only [palette, mem_filter, mem_univ, true_and] at hci hcj
  obtain ⟨s, rfl⟩ := hci
  obtain ⟨t, ht⟩ := hcj
  exact (fulfillment_ne_of_conflict hr (thresholdConflict hij s t)
    (thresholdColor_spec r hr i s) (thresholdColor_spec r hr j t)) ht.symm

theorem palette_card_le_two (d : ℕ) (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (i : Fin d) : (palette d r hr i).card ≤ 2 := by
  apply card_eq_two_le_of_pairwiseDisjoint (palette d r hr)
  · intro j k hjk
    exact palette_disjoint d r hr hjk
  · exact palette_nonempty d r hr

theorem exists_selectedThresholds (d : ℕ)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (i : Fin d) :
    ∃ s : Fin (gridM d + 2) → Fin (gridN d - 1), StrictMono s ∧
      ∃ c, ∀ j, thresholdColor r hr i (s j) = c := by
  apply exists_monochromatic (thresholdColor r hr i) (k := gridM d + 2)
  · have := gridM_pos d
    omega
  · simp only [Fintype.card_fin, gridN_sub_one]
    exact le_rfl
  · have himg : univ.image (thresholdColor r hr i) = palette d r hr i := by
      ext c
      simp [palette, eq_comm]
    rw [himg]
    exact palette_card_le_two d r hr i

noncomputable def selectedThreshold (d : ℕ)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (i : Fin d) : Fin (gridM d + 2) → Fin (gridN d - 1) :=
  (exists_selectedThresholds d r hr i).choose

noncomputable def selectedColor (d : ℕ)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (i : Fin d) : Fin (d + 1) :=
  (exists_selectedThresholds d r hr i).choose_spec.2.choose

theorem selectedThreshold_strictMono (d : ℕ)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (i : Fin d) : StrictMono (selectedThreshold d r hr i) :=
  (exists_selectedThresholds d r hr i).choose_spec.1

theorem selectedThreshold_color (d : ℕ)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) (i : Fin d) (j : Fin (gridM d + 2)) :
    thresholdColor r hr i (selectedThreshold d r hr i j) = selectedColor d r hr i :=
  (exists_selectedThresholds d r hr i).choose_spec.2.choose_spec j

def selectedZero (d : ℕ) : Fin (gridM d + 2) :=
  ⟨0, by have := gridM_pos d; omega⟩

theorem selectedColor_ne (d : ℕ)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) {i j : Fin d} (hij : i ≠ j) :
    selectedColor d r hr i ≠ selectedColor d r hr j := by
  intro h
  have hne := fulfillment_ne_of_conflict hr
    (thresholdConflict hij (selectedThreshold d r hr i (selectedZero d))
      (selectedThreshold d r hr j (selectedZero d)))
    (thresholdColor_spec r hr i (selectedThreshold d r hr i (selectedZero d)))
    (thresholdColor_spec r hr j (selectedThreshold d r hr j (selectedZero d)))
  rw [selectedThreshold_color, selectedThreshold_color, h] at hne
  exact hne rfl

theorem exists_spareColor (d : ℕ)
    (r : Fin (d + 1) → RankedOrder (Elem (Grid d (gridN d))))
    (hr : IsRealizer (· ≤ ·) r) :
    ∃ γ : Fin (d + 1), ∀ i, selectedColor d r hr i ≠ γ := by
  apply exists_unused_color (selectedColor d r hr)
  simp

end KiwiLean.S0714
