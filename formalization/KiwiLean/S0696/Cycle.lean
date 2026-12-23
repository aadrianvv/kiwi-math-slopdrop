module

public import KiwiLean.S0696.UniqueSums

@[expose] public section

namespace KiwiLean.S0696

noncomputable section

lemma ne_of_normalSwap {D : ℕ} {b c : Fin D → ℤ} (h : NormalSwap b c) : b ≠ c := by
  obtain ⟨r, t, a, hrt, ha, hbr, hcr, hbt, hct, hother⟩ := h
  intro heq
  have hr := congrFun heq r
  rw [hbr, hcr] at hr
  omega

lemma ne_of_skipCycle {D : ℕ} {b c : Fin D → ℤ} (h : SkipCycle b c) : b ≠ c := by
  obtain ⟨r, u, t, a, hru, hrt, hut, ha, hbr, hcr, hbu, hcu, hbt, hct, hother⟩ := h
  intro heq
  have hr := congrFun heq r
  rw [hbr, hcr] at hr
  omega

theorem exists_normal_pair_skipCycle (D a : ℕ) (ha : 0 < a) (haD : a + 2 ≤ D) :
    ∃ (r u t : Fin D) (middle left right : Equiv.Perm (Fin D)),
      r ≠ u ∧ r ≠ t ∧ u ≠ t ∧
      middle = Equiv.refl (Fin D) ∧
      NormalSwap (permVec middle) (permVec left) ∧
      NormalSwap (permVec middle) (permVec right) ∧
      SkipCycle (permVec right) (permVec left) := by
  let r : Fin D := ⟨a - 1, by omega⟩
  let u : Fin D := ⟨a, by omega⟩
  let t : Fin D := ⟨a + 1, by omega⟩
  have hru : r ≠ u := by
    intro h
    have := congrArg Fin.val h
    dsimp [r, u] at this
    omega
  have hrt : r ≠ t := by
    intro h
    have := congrArg Fin.val h
    dsimp [r, t] at this
    omega
  have hut : u ≠ t := by
    intro h
    have := congrArg Fin.val h
    dsimp [u, t] at this
    omega
  let middle : Equiv.Perm (Fin D) := Equiv.refl (Fin D)
  let left : Equiv.Perm (Fin D) := Equiv.swap r u
  let right : Equiv.Perm (Fin D) := Equiv.swap u t
  have hmr : permVec middle r = (a : ℤ) := by
    simp [permVec, middle, r]
    omega
  have hmu : permVec middle u = (a : ℤ) + 1 := by
    simp [permVec, middle, u]
  have hmt : permVec middle t = (a : ℤ) + 2 := by
    simp [permVec, middle, t]
    omega
  have hlr : permVec left r = (a : ℤ) + 1 := by
    unfold permVec left
    rw [Equiv.swap_apply_left]
  have hlu : permVec left u = (a : ℤ) := by
    unfold permVec left
    rw [Equiv.swap_apply_right]
    dsimp [r]
    omega
  have hlt : permVec left t = (a : ℤ) + 2 := by
    unfold permVec left
    rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hrt) (Ne.symm hut)]
    exact hmt
  have hrr : permVec right r = (a : ℤ) := by
    unfold permVec right
    rw [Equiv.swap_apply_of_ne_of_ne hru hrt]
    exact hmr
  have hru' : permVec right u = (a : ℤ) + 2 := by
    unfold permVec right
    rw [Equiv.swap_apply_left]
    exact hmt
  have hrt' : permVec right t = (a : ℤ) + 1 := by
    unfold permVec right
    rw [Equiv.swap_apply_right]
  have hmiddle_left : NormalSwap (permVec middle) (permVec left) := by
    refine ⟨r, u, (a : ℤ), hru, by exact_mod_cast ha, hmr, hlr, hmu, hlu, ?_⟩
    intro j hjr hju
    unfold permVec left
    rw [Equiv.swap_apply_of_ne_of_ne hjr hju]
    rfl
  have hmiddle_right : NormalSwap (permVec middle) (permVec right) := by
    refine ⟨u, t, (a : ℤ) + 1, hut, by omega, hmu, hru', hmt, hrt', ?_⟩
    intro j hju hjt
    unfold permVec right
    rw [Equiv.swap_apply_of_ne_of_ne hju hjt]
    rfl
  have hskip : SkipCycle (permVec right) (permVec left) := by
    refine ⟨r, u, t, (a : ℤ), hru, hrt, hut, by exact_mod_cast ha,
      hrr, hlr, hru', hlu, hrt', hlt, ?_⟩
    intro j hjr hju hjt
    unfold permVec left right
    rw [Equiv.swap_apply_of_ne_of_ne hju hjt,
      Equiv.swap_apply_of_ne_of_ne hjr hju]
  exact ⟨r, u, t, middle, left, right, hru, hrt, hut, rfl, hmiddle_left, hmiddle_right, hskip⟩

end

end KiwiLean.S0696
