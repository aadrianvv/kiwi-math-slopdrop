import KiwiLean.R400.BEPerimeterCoordinate

namespace KiwiLean.R400.BEPerimeterSides
open Complex Set BECompactQuadrilateral BEPerimeterCoordinate ReflectedSlit
noncomputable section

theorem height_zero_of_one_le {x : ℝ} (hx : 1 ≤ x) : lowerHeight x = 0 := by
  apply Real.sqrt_eq_zero_of_nonpos
  nlinarith only [mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ x - 1 by linarith)]

theorem coord_zero : coordinate 0 = 0 := left (by simp) |>.trans (by simp [height, lowerHeight])
theorem coord_one : coordinate 1 = 1 :=
  (bottom (by norm_num [lowerHeight] : (1 : ℂ).im = lowerHeight (1 : ℂ).re)).trans (by simp)
theorem coord_two : coordinate 2 = 2 := by
  have hh : (2 : ℂ).im = lowerHeight (2 : ℂ).re := by
    rw [height_zero_of_one_le (by norm_num)]
    norm_num
  rw [bottom hh]
  norm_num

theorem coord_left_side {z : ℂ} (hz : z ∈ finiteBoundary) (hc : coordinate z < 0) :
    z ∈ slitSide ∧ z.re = 0 := by
  have hre : z.re = 0 := by
    rw [reconstruct_re hz, max_eq_left ((min_le_right _ _).trans hc.le)]
  have he : height z = -coordinate z := by linarith only [left hre]
  have hi : 0 < z.im := by
    unfold height at he
    rw [hre, show lowerHeight 0 = 0 by simp [lowerHeight], sub_zero] at he
    linarith only [hc, he]
  exact ⟨⟨hi, Or.inl hre⟩, hre⟩

theorem coord_right_side {z : ℂ} (hz : z ∈ finiteBoundary) (hc : 2 < coordinate z) :
    z ∈ slitSide ∧ z.re = 2 := by
  have hre : z.re = 2 := by
    rw [reconstruct_re hz, min_eq_left hc.le, max_eq_right (by norm_num : (0 : ℝ) ≤ 2)]
  have hi : 0 < z.im := by
    have he := right hre
    unfold height at he
    rw [hre, height_zero_of_one_le (by norm_num : (1 : ℝ) ≤ 2), sub_zero] at he
    linarith only [hc, he]
  exact ⟨⟨hi, Or.inr (Or.inl hre)⟩, hre⟩

theorem coord_on_bottom {z : ℂ} (hz : z ∈ finiteBoundary)
    (h0 : 0 < coordinate z) (h2 : coordinate z < 2) :
    z.re = coordinate z ∧ z.im = lowerHeight z.re := by
  have hp := reconstruct_height hz
  rw [max_eq_left (neg_nonpos.mpr h0.le), max_eq_left (sub_nonpos.mpr h2.le), add_zero] at hp
  exact ⟨by rw [reconstruct_re hz, min_eq_right h2.le, max_eq_right h0.le],
    sub_eq_zero.mp hp⟩

theorem coord_round_side {z : ℂ} (hz : z ∈ finiteBoundary)
    (h0 : 0 < coordinate z) (h1 : coordinate z < 1) :
    z ∈ slitSide ∧ Complex.normSq (z - 1/2) = 1/4 := by
  have bot := coord_on_bottom hz h0 (by linarith only [h1])
  have p : 0 < z.re - z.re ^ 2 := by
    rw [bot.1]
    nlinarith only [mul_pos h0 (show 0 < 1 - coordinate z by linarith)]
  have pos : 0 < z.im := by
    rw [bot.2]
    exact Real.sqrt_pos_of_pos p
  have sq : z.im ^ 2 = z.re - z.re ^ 2 := by
    rw [bot.2]
    exact Real.sq_sqrt p.le
  have circle : Complex.normSq (z - 1/2) = 1/4 := by
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      show (1/2 : ℂ).re = 1/2 by norm_num,
      show (1/2 : ℂ).im = 0 by norm_num, sub_zero]
    nlinarith only [sq]
  exact ⟨⟨pos, Or.inr (Or.inr circle)⟩, circle⟩

theorem coord_flat_side {z : ℂ} (hz : z ∈ finiteBoundary)
    (h1 : 1 < coordinate z) (h2 : coordinate z < 2) :
    z.re = coordinate z ∧ z.im = 0 := by
  have bot := coord_on_bottom hz (by linarith only [h1]) h2
  exact ⟨bot.1, bot.2.trans (height_zero_of_one_le (bot.1.symm ▸ h1.le))⟩

end
end KiwiLean.R400.BEPerimeterSides
