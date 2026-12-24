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
    Fin (n + 1) × Fin (n + 1) × (Fin n → Fin (gridM (n + 1))) :=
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

theorem interiorValid_interiorIndex (n : ℕ) (w : Fin (n + 1) → Fin (gridM (n + 1))) :
    InteriorValid (n + 1) (fun j => ((interiorIndex (n + 1) w j).val : ℤ)) := by
  intro j
  have hj := (w j).isLt
  simp only [interiorIndex_val]
  omega

theorem interiorIndex_injective (n : ℕ) :
    Function.Injective (interiorIndex (n + 1)) := by
  intro w v h
  funext j
  apply Fin.ext
  have hj := congrArg (fun s : Extended (n + 1) => (s j).val) h
  simp only [interiorIndex_val] at hj
  omega

theorem interiorOfValid_eq_of_val_int (n : ℕ)
    (w : Fin (n + 1) → Fin (gridM (n + 1))) (s : Fin (n + 1) → ℤ)
    (h : InteriorValid (n + 1) s)
    (hs : ∀ j, s j = ((interiorIndex (n + 1) w j).val : ℤ)) :
    interiorOfValid (n + 1) s h = w := by
  funext j
  apply Fin.ext
  change (s j).toNat - 1 = (w j).val
  rw [hs j]
  simp only [interiorIndex_val, Int.toNat_natCast]
  omega

theorem shiftA_interiorIndex_eq_of_entrance_eq (n : ℕ)
    {w v : Fin (n + 1) → Fin (gridM (n + 1))} {i : Fin (n + 1)}
    (he : entrance n w i = entrance n v i) :
    shiftA (n + 1) (interiorIndex (n + 1) w) i (entranceStep n w i : ℤ) =
      shiftA (n + 1) (interiorIndex (n + 1) v) i (entranceStep n v i : ℤ) := by
  have hindex : entranceIndex n w i = entranceIndex n v i := by
    rw [← interiorIndex_entrance n w i, ← interiorIndex_entrance n v i, he]
  funext j
  rw [← entranceIndex_val_int n w i j, ← entranceIndex_val_int n v i j, hindex]

theorem eq_of_entrance_eq_of_step_eq (n : ℕ)
    {w v : Fin (n + 1) → Fin (gridM (n + 1))} {i : Fin (n + 1)}
    (he : entrance n w i = entrance n v i)
    (hst : entranceStep n w i = entranceStep n v i) : w = v := by
  apply interiorIndex_injective n
  funext j
  apply Fin.ext
  have hshift := shiftA_interiorIndex_eq_of_entrance_eq n he
  rw [hst] at hshift
  have hj := congrArg (fun q : Fin (n + 1) → ℤ => q j) hshift
  by_cases hji : j = i
  · subst j
    simp only [shiftA, ↓reduceIte] at hj
    omega
  · simp only [shiftA, hji, ↓reduceIte] at hj
    omega

theorem val_eq_shiftB_of_shiftA_eq (d : ℕ) {a b : Extended d} {i : Fin d}
    {s t : ℕ} (h : shiftA d a i (s : ℤ) = shiftA d b i (t : ℤ)) (hst : s ≤ t) :
    (fun j => ((b j).val : ℤ)) = shiftB d a i ((t - s : ℕ) : ℤ) := by
  funext j
  have hj := congrArg (fun q : Fin d → ℤ => q j) h
  have hsub : (((t - s : ℕ) : ℤ)) = (t : ℤ) - (s : ℤ) := by omega
  rw [hsub]
  by_cases hji : j = i
  · subst j
    simp only [shiftA, shiftB, ↓reduceIte] at hj ⊢
    omega
  · simp only [shiftA, shiftB, hji, ↓reduceIte] at hj ⊢
    omega

theorem val_eq_shiftA_of_shiftA_eq (d : ℕ) {a b : Extended d} {i : Fin d}
    {s t : ℕ} (h : shiftA d a i (s : ℤ) = shiftA d b i (t : ℤ)) (hst : s ≤ t) :
    (fun j => ((a j).val : ℤ)) = shiftA d b i ((t - s : ℕ) : ℤ) := by
  funext j
  have hj := congrArg (fun q : Fin d → ℤ => q j) h
  have hsub : (((t - s : ℕ) : ℤ)) = (t : ℤ) - (s : ℤ) := by omega
  rw [hsub]
  by_cases hji : j = i
  · subst j
    simp only [shiftA, ↓reduceIte] at hj ⊢
    omega
  · simp only [shiftA, hji, ↓reduceIte] at hj ⊢
    omega

theorem eq_of_entrance_eq_of_plus_of_step_lt (n : ℕ)
    (r : Fin (n + 1 + 1) → RankedOrder (Elem (Grid (n + 1) (gridN (n + 1)))))
    (hr : IsRealizer (· ≤ ·) r) (γ : Fin (n + 1 + 1))
    (hγ : ∀ i, selectedColor (n + 1) r hr i ≠ γ)
    {w v : Fin (n + 1) → Fin (gridM (n + 1))} {i : Fin (n + 1)}
    (hw : IsPlus (n + 1) (Nat.succ_pos n) r hr γ w)
    (hv : IsPlus (n + 1) (Nat.succ_pos n) r hr γ v)
    (hiw : direction n r hr γ hγ w = i)
    (he : entrance n w i = entrance n v i)
    (hst : entranceStep n w i < entranceStep n v i) : w = v := by
  have hshift := shiftA_interiorIndex_eq_of_entrance_eq n he
  have hrel := val_eq_shiftB_of_shiftA_eq (n + 1) hshift (Nat.le_of_lt hst)
  have hvalid : InteriorValid (n + 1)
      (shiftB (n + 1) (interiorIndex (n + 1) w) i
        ((entranceStep n v i - entranceStep n w i : ℕ) : ℤ)) := by
    rw [← hrel]
    exact interiorValid_interiorIndex n v
  have hend : interiorOfValid (n + 1) _ hvalid = v :=
    interiorOfValid_eq_of_val_int n v _ hvalid (fun j => (congrFun hrel j).symm)
  have hi : Request.color r hr (minusRequest (n + 1) (Nat.succ_pos n) r hr w) =
      selectedColor (n + 1) r hr i := by
    rw [← hiw]
    exact direction_spec_plus n r hr γ hγ w hw
  have ht : (0 : ℤ) < ((entranceStep n v i - entranceStep n w i : ℕ) : ℤ) := by
    omega
  have hnot := not_isPlus_endpoint_of_plus (n + 1) (Nat.succ_pos n) r hr w γ hγ hw i hi
    ((entranceStep n v i - entranceStep n w i : ℕ) : ℤ) ht hvalid
  exfalso
  apply hnot
  rw [hend]
  exact hv

theorem eq_of_entrance_eq_of_not_plus_of_step_lt (n : ℕ)
    (r : Fin (n + 1 + 1) → RankedOrder (Elem (Grid (n + 1) (gridN (n + 1)))))
    (hr : IsRealizer (· ≤ ·) r) (γ : Fin (n + 1 + 1))
    (hγ : ∀ i, selectedColor (n + 1) r hr i ≠ γ)
    {w v : Fin (n + 1) → Fin (gridM (n + 1))} {i : Fin (n + 1)}
    (hw : ¬IsPlus (n + 1) (Nat.succ_pos n) r hr γ w)
    (hv : ¬IsPlus (n + 1) (Nat.succ_pos n) r hr γ v)
    (hiv : direction n r hr γ hγ v = i)
    (he : entrance n w i = entrance n v i)
    (hst : entranceStep n w i < entranceStep n v i) : w = v := by
  have hshift := shiftA_interiorIndex_eq_of_entrance_eq n he
  have hrel := val_eq_shiftA_of_shiftA_eq (n + 1) hshift (Nat.le_of_lt hst)
  have hvalid : InteriorValid (n + 1)
      (shiftA (n + 1) (interiorIndex (n + 1) v) i
        ((entranceStep n v i - entranceStep n w i : ℕ) : ℤ)) := by
    rw [← hrel]
    exact interiorValid_interiorIndex n w
  have hend : interiorOfValid (n + 1) _ hvalid = w :=
    interiorOfValid_eq_of_val_int n w _ hvalid (fun j => (congrFun hrel j).symm)
  have hi : Request.color r hr (plusRequest (n + 1) (Nat.succ_pos n) r hr v) =
      selectedColor (n + 1) r hr i := by
    rw [← hiv]
    exact direction_spec_not_plus n r hr γ hγ v hv
  have ht : (0 : ℤ) < ((entranceStep n v i - entranceStep n w i : ℕ) : ℤ) := by
    omega
  have hp := isPlus_endpoint_of_not_plus (n + 1) (Nat.succ_pos n) r hr v γ hγ hv i hi
    ((entranceStep n v i - entranceStep n w i : ℕ) : ℤ) ht hvalid
  rw [hend] at hp
  exact (hw hp).elim

theorem exists_direction_entrance_eq_of_entranceFace_eq (n : ℕ)
    (r : Fin (n + 1 + 1) → RankedOrder (Elem (Grid (n + 1) (gridN (n + 1)))))
    (hr : IsRealizer (· ≤ ·) r) (γ : Fin (n + 1 + 1))
    (hγ : ∀ i, selectedColor (n + 1) r hr i ≠ γ)
    {w v : Fin (n + 1) → Fin (gridM (n + 1))}
    (h : entranceFace n r hr γ hγ w = entranceFace n r hr γ hγ v) :
    ∃ i, direction n r hr γ hγ w = i ∧ direction n r hr γ hγ v = i ∧
      entrance n w i = entrance n v i := by
  unfold entranceFace at h
  dsimp only at h
  injection h with hi hrest
  injection hrest with hk hremove
  refine ⟨direction n r hr γ hγ v, hi, rfl, ?_⟩
  rw [hi] at hk hremove
  exact entrance_eq_of_face_eq n hk hremove

theorem eq_of_entranceFace_eq_of_plus (n : ℕ)
    (r : Fin (n + 1 + 1) → RankedOrder (Elem (Grid (n + 1) (gridN (n + 1)))))
    (hr : IsRealizer (· ≤ ·) r) (γ : Fin (n + 1 + 1))
    (hγ : ∀ i, selectedColor (n + 1) r hr i ≠ γ)
    {w v : Fin (n + 1) → Fin (gridM (n + 1))}
    (hw : IsPlus (n + 1) (Nat.succ_pos n) r hr γ w)
    (hv : IsPlus (n + 1) (Nat.succ_pos n) r hr γ v)
    (h : entranceFace n r hr γ hγ w = entranceFace n r hr γ hγ v) : w = v := by
  obtain ⟨i, hiw, hiv, he⟩ := exists_direction_entrance_eq_of_entranceFace_eq n r hr γ hγ h
  rcases lt_trichotomy (entranceStep n w i) (entranceStep n v i) with hlt | heq | hgt
  · exact eq_of_entrance_eq_of_plus_of_step_lt n r hr γ hγ hw hv hiw he hlt
  · exact eq_of_entrance_eq_of_step_eq n he heq
  · exact (eq_of_entrance_eq_of_plus_of_step_lt n r hr γ hγ hv hw hiv he.symm hgt).symm

theorem eq_of_entranceFace_eq_of_not_plus (n : ℕ)
    (r : Fin (n + 1 + 1) → RankedOrder (Elem (Grid (n + 1) (gridN (n + 1)))))
    (hr : IsRealizer (· ≤ ·) r) (γ : Fin (n + 1 + 1))
    (hγ : ∀ i, selectedColor (n + 1) r hr i ≠ γ)
    {w v : Fin (n + 1) → Fin (gridM (n + 1))}
    (hw : ¬IsPlus (n + 1) (Nat.succ_pos n) r hr γ w)
    (hv : ¬IsPlus (n + 1) (Nat.succ_pos n) r hr γ v)
    (h : entranceFace n r hr γ hγ w = entranceFace n r hr γ hγ v) : w = v := by
  obtain ⟨i, hiw, hiv, he⟩ := exists_direction_entrance_eq_of_entranceFace_eq n r hr γ hγ h
  rcases lt_trichotomy (entranceStep n w i) (entranceStep n v i) with hlt | heq | hgt
  · exact eq_of_entrance_eq_of_not_plus_of_step_lt n r hr γ hγ hw hv hiv he hlt
  · exact eq_of_entrance_eq_of_step_eq n he heq
  · exact (eq_of_entrance_eq_of_not_plus_of_step_lt n r hr γ hγ hv hw hiw he.symm hgt).symm

end

end KiwiLean.S0714
