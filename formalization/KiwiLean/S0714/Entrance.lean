module

public import KiwiLean.S0714.Propagation

@[expose] public section

namespace KiwiLean.S0714

open Elem Finset

noncomputable section

noncomputable def direction (n : ℕ)
    (r : Fin (n + 1 + 1) → RankedOrder (Elem (Grid (n + 1) (gridN (n + 1)))))
    (hr : IsRealizer (· ≤ ·) r) (γ : Fin (n + 1 + 1))
    (hγ : ∀ i, selectedColor (n + 1) r hr i ≠ γ)
    (w : Fin (n + 1) → Fin (gridM (n + 1))) : Fin (n + 1) := by
  classical
  by_cases h : IsPlus (n + 1) (Nat.succ_pos n) r hr γ w
  · exact (exists_minus_color_of_plus (n + 1) (Nat.succ_pos n) r hr w γ hγ h).choose
  · exact (exists_plus_color_of_not_plus (n + 1) (Nat.succ_pos n) r hr w γ hγ h).choose

theorem direction_spec_plus (n : ℕ)
    (r : Fin (n + 1 + 1) → RankedOrder (Elem (Grid (n + 1) (gridN (n + 1)))))
    (hr : IsRealizer (· ≤ ·) r) (γ : Fin (n + 1 + 1))
    (hγ : ∀ i, selectedColor (n + 1) r hr i ≠ γ)
    (w : Fin (n + 1) → Fin (gridM (n + 1))) (hw : IsPlus (n + 1) (Nat.succ_pos n) r hr γ w) :
    Request.color r hr (minusRequest (n + 1) (Nat.succ_pos n) r hr w) =
      selectedColor (n + 1) r hr (direction n r hr γ hγ w) := by
  classical
  unfold direction
  rw [dite_eq_left hw]
  exact Classical.choose_spec
    (exists_minus_color_of_plus (n + 1) (Nat.succ_pos n) r hr w γ hγ hw)

theorem direction_spec_not_plus (n : ℕ)
    (r : Fin (n + 1 + 1) → RankedOrder (Elem (Grid (n + 1) (gridN (n + 1)))))
    (hr : IsRealizer (· ≤ ·) r) (γ : Fin (n + 1 + 1))
    (hγ : ∀ i, selectedColor (n + 1) r hr i ≠ γ)
    (w : Fin (n + 1) → Fin (gridM (n + 1))) (hw : ¬IsPlus (n + 1) (Nat.succ_pos n) r hr γ w) :
    Request.color r hr (plusRequest (n + 1) (Nat.succ_pos n) r hr w) =
      selectedColor (n + 1) r hr (direction n r hr γ hγ w) := by
  classical
  unfold direction
  rw [dite_eq_right hw]
  exact Classical.choose_spec
    (exists_plus_color_of_not_plus (n + 1) (Nat.succ_pos n) r hr w γ hγ hw)

noncomputable def entranceStep (n : ℕ) (w : Fin (n + 1) → Fin (gridM (n + 1)))
    (i : Fin (n + 1)) : ℕ := by
  classical
  exact Nat.findGreatest
    (fun t : ℕ => InteriorValid (n + 1)
      (shiftA (n + 1) (interiorIndex (n + 1) w) i (t : ℤ))) (gridM (n + 1))

theorem interiorValid_shiftA_zero (n : ℕ) (w : Fin (n + 1) → Fin (gridM (n + 1)))
    (i : Fin (n + 1)) :
    InteriorValid (n + 1) (shiftA (n + 1) (interiorIndex (n + 1) w) i 0) := by
  intro j
  have hj := (w j).isLt
  by_cases hji : j = i <;> simp [shiftA, interiorIndex, hji] at * <;> omega

theorem entranceStep_spec (n : ℕ) (w : Fin (n + 1) → Fin (gridM (n + 1)))
    (i : Fin (n + 1)) :
    InteriorValid (n + 1)
      (shiftA (n + 1) (interiorIndex (n + 1) w) i (entranceStep n w i : ℤ)) := by
  classical
  unfold entranceStep
  exact Nat.findGreatest_spec
    (P := fun t : ℕ => InteriorValid (n + 1)
      (shiftA (n + 1) (interiorIndex (n + 1) w) i (t : ℤ)))
    (m := 0) (Nat.zero_le _) (by simpa using interiorValid_shiftA_zero n w i)

theorem entranceStep_le (n : ℕ) (w : Fin (n + 1) → Fin (gridM (n + 1)))
    (i : Fin (n + 1)) : entranceStep n w i ≤ gridM (n + 1) := by
  classical
  exact Nat.findGreatest_le _

theorem not_interiorValid_shiftA_gridM (n : ℕ) (w : Fin (n + 1) → Fin (gridM (n + 1)))
    (i : Fin (n + 1)) :
    ¬InteriorValid (n + 1)
      (shiftA (n + 1) (interiorIndex (n + 1) w) i (gridM (n + 1) : ℤ)) := by
  intro h
  have hi := h i
  have hw := (w i).isLt
  simp [shiftA, interiorIndex] at hi
  omega

theorem entranceStep_lt (n : ℕ) (w : Fin (n + 1) → Fin (gridM (n + 1)))
    (i : Fin (n + 1)) : entranceStep n w i < gridM (n + 1) := by
  have hle := entranceStep_le n w i
  have hne : entranceStep n w i ≠ gridM (n + 1) := by
    intro h
    have hs := entranceStep_spec n w i
    rw [h] at hs
    exact not_interiorValid_shiftA_gridM n w i hs
  omega

theorem entranceStep_succ_invalid (n : ℕ) (w : Fin (n + 1) → Fin (gridM (n + 1)))
    (i : Fin (n + 1)) :
    ¬InteriorValid (n + 1)
      (shiftA (n + 1) (interiorIndex (n + 1) w) i ((entranceStep n w i + 1 : ℕ) : ℤ)) := by
  classical
  apply Nat.findGreatest_is_greatest
    (P := fun t : ℕ => InteriorValid (n + 1)
      (shiftA (n + 1) (interiorIndex (n + 1) w) i (t : ℤ)))
    (n := gridM (n + 1)) (k := entranceStep n w i + 1)
  · change entranceStep n w i < entranceStep n w i + 1
    omega
  · have := entranceStep_lt n w i
    omega

noncomputable def entranceIndex (n : ℕ) (w : Fin (n + 1) → Fin (gridM (n + 1)))
    (i : Fin (n + 1)) : Extended (n + 1) :=
  ofInt (n + 1) _ (entranceStep_spec n w i).valid

noncomputable def entrance (n : ℕ) (w : Fin (n + 1) → Fin (gridM (n + 1)))
    (i : Fin (n + 1)) : Fin (n + 1) → Fin (gridM (n + 1)) :=
  interiorOfValid (n + 1) _ (entranceStep_spec n w i)

theorem interiorIndex_entrance (n : ℕ) (w : Fin (n + 1) → Fin (gridM (n + 1)))
    (i : Fin (n + 1)) : interiorIndex (n + 1) (entrance n w i) = entranceIndex n w i :=
  interiorIndex_interiorOfValid (n + 1) _ (entranceStep_spec n w i)

theorem entranceIndex_val_int (n : ℕ) (w : Fin (n + 1) → Fin (gridM (n + 1)))
    (i j : Fin (n + 1)) :
    ((entranceIndex n w i j).val : ℤ) =
      shiftA (n + 1) (interiorIndex (n + 1) w) i (entranceStep n w i : ℤ) j :=
  ofInt_val_int (n + 1) _ (entranceStep_spec n w i).valid j

theorem shiftB_entranceIndex (n : ℕ) (w : Fin (n + 1) → Fin (gridM (n + 1)))
    (i : Fin (n + 1)) :
    shiftB (n + 1) (entranceIndex n w i) i (entranceStep n w i : ℤ) =
      fun j => ((interiorIndex (n + 1) w j).val : ℤ) := by
  funext j
  simp only [shiftB, entranceIndex_val_int]
  by_cases hji : j = i
  · subst j
    simp [shiftA]
  · simp [shiftA, hji]

theorem entranceBoundary (n : ℕ) (w : Fin (n + 1) → Fin (gridM (n + 1)))
    (i : Fin (n + 1)) :
    (entranceIndex n w i i).val = gridM (n + 1) ∨
      ∃ j, j ≠ i ∧ (entranceIndex n w i j).val = 1 := by
  by_contra! h
  apply entranceStep_succ_invalid n w i
  intro j
  have hvalid := entranceStep_spec n w i j
  have heq := entranceIndex_val_int n w i j
  by_cases hji : j = i
  · subst j
    simp [shiftA] at *
    omega
  · have hj := h.2 j hji
    simp [shiftA, hji] at *
    omega

def facePredicate (n : ℕ) (w : Fin (n + 1) → Fin (gridM (n + 1)))
    (i k : Fin (n + 1)) : Prop :=
  if k = i then (entrance n w i k).val = gridM (n + 1) - 1
  else (entrance n w i k).val = 0

theorem exists_facePredicate (n : ℕ) (w : Fin (n + 1) → Fin (gridM (n + 1)))
    (i : Fin (n + 1)) : ∃ k, facePredicate n w i k := by
  rcases entranceBoundary n w i with hi | ⟨j, hji, hj⟩
  · refine ⟨i, ?_⟩
    have h := congrArg (fun s : Extended (n + 1) => (s i).val)
      (interiorIndex_entrance n w i)
    simp only [interiorIndex_val] at h
    simp only [facePredicate, ↓reduceIte]
    omega
  · refine ⟨j, ?_⟩
    have h := congrArg (fun s : Extended (n + 1) => (s j).val)
      (interiorIndex_entrance n w i)
    simp only [interiorIndex_val] at h
    simp only [facePredicate, hji, ↓reduceIte]
    omega

noncomputable def faceLabel (n : ℕ) (w : Fin (n + 1) → Fin (gridM (n + 1)))
    (i : Fin (n + 1)) : Fin (n + 1) := by
  classical
  exact Fin.find (facePredicate n w i) (exists_facePredicate n w i)

theorem faceLabel_spec (n : ℕ) (w : Fin (n + 1) → Fin (gridM (n + 1)))
    (i : Fin (n + 1)) : facePredicate n w i (faceLabel n w i) := by
  classical
  exact Fin.find_spec _

noncomputable def entranceFace (n : ℕ)
    (r : Fin (n + 1 + 1) → RankedOrder (Elem (Grid (n + 1) (gridN (n + 1)))))
    (hr : IsRealizer (· ≤ ·) r) (γ : Fin (n + 1 + 1))
    (hγ : ∀ i, selectedColor (n + 1) r hr i ≠ γ)
    (w : Fin (n + 1) → Fin (gridM (n + 1))) :
    Σ _i : Fin (n + 1), Fin (n + 1) × (Fin n → Fin (gridM (n + 1))) :=
  let i := direction n r hr γ hγ w
  let k := faceLabel n w i
  ⟨i, k, Fin.removeNth k (entrance n w i)⟩

theorem entrance_eq_of_face_eq (n : ℕ) {w v : Fin (n + 1) → Fin (gridM (n + 1))}
    {i : Fin (n + 1)} (hlabel : faceLabel n w i = faceLabel n v i)
    (hremove : Fin.removeNth (faceLabel n w i) (entrance n w i) =
      Fin.removeNth (faceLabel n v i) (entrance n v i)) :
    entrance n w i = entrance n v i := by
  let k := faceLabel n w i
  have hw := faceLabel_spec n w i
  have hv := faceLabel_spec n v i
  rw [← hlabel] at hv hremove
  change facePredicate n w i k at hw
  change facePredicate n v i k at hv
  have hcoord : entrance n w i k = entrance n v i k := by
    apply Fin.ext
    by_cases hki : k = i
    · simp only [facePredicate, ite_eq_left hki] at hw hv
      exact hw.trans hv.symm
    · simp only [facePredicate, ite_eq_right hki] at hw hv
      exact hw.trans hv.symm
  have hwrec : Fin.insertNth k (entrance n w i k) (Fin.removeNth k (entrance n w i)) =
      entrance n w i := by
    simp
  have hvrec : Fin.insertNth k (entrance n v i k) (Fin.removeNth k (entrance n v i)) =
      entrance n v i := by
    simp
  calc
    entrance n w i = Fin.insertNth k (entrance n w i k) (Fin.removeNth k (entrance n w i)) :=
      hwrec.symm
    _ = Fin.insertNth k (entrance n v i k) (Fin.removeNth k (entrance n v i)) := by
      rw [hcoord, hremove]
    _ = entrance n v i := hvrec

end

end KiwiLean.S0714
