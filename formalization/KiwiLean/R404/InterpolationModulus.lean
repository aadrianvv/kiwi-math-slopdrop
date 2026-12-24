import KiwiLean.R404.InterpolationError

/-! R404 §5: actual piecewise-affine interpolation is Lipschitz on a
positive mesh window whenever the next scaled differences are uniformly
bounded on the intervening grid indices. Unlike the floored modulus,
there is no additive mesh error. -/

namespace KiwiLean.R404

theorem interpolation_modulus {M C B x y : ℝ} (hM : 0 < M) 
    (hx : 0 ≤ x) (hxy : x ≤ y) (j : ℕ) (q : ℕ → ℝ)
    (bound : ∀ k, ⌊M*x⌋₊ ≤ k → k ≤ ⌊M*y⌋₊ → |scaled M C (j+1) q k| ≤ B) :
    |flooredInterpolation M C j q y - flooredInterpolation M C j q x| ≤ B * (y-x) := by
  let m := ⌊M*x⌋₊
  let n := ⌊M*y⌋₊
  have hn : m ≤ n := Nat.floor_mono (mul_le_mul_of_nonneg_left hxy hM.le)
  have hy : 0 ≤ y := hx.trans hxy
  change |gridCell M C j q n y - gridCell M C j q m x| ≤ _
  by_cases eq : m = n
  · rw [← eq, gridCell_difference hM.ne', abs_mul, abs_of_nonneg (sub_nonneg.mpr hxy),
      mul_comm (y-x)]
    exact mul_le_mul_of_nonneg_right (bound m le_rfl hn) (sub_nonneg.mpr hxy)
  · have mn : m+1 ≤ n := by omega
    let a : ℝ := ((m+1 : ℕ) : ℝ) / M
    let b : ℝ := (n : ℝ) / M
    have xa : x ≤ a := by
      have hh := Nat.lt_floor_add_one (M*x)
      apply le_of_lt
      apply (lt_div_iff₀ hM).2
      simpa only [a, Nat.cast_succ, m, mul_comm x M] using hh
    have by' : b ≤ y := by
      apply (div_le_iff₀ hM).2
      simpa only [n, mul_comm y M] using Nat.floor_le (mul_nonneg hM.le hy)
    have ab : a ≤ b := div_le_div_of_nonneg_right (Nat.cast_le.mpr mn) hM.le
    have lx : |scaled M C j q (m+1) - gridCell M C j q m x| ≤ B * (a-x) := by
      rw [← gridCell_right hM.ne' j m q, gridCell_difference hM.ne', abs_mul]
      change |a-x| * |scaled M C (j+1) q m| ≤ _
      rw [abs_of_nonneg (sub_nonneg.mpr xa), mul_comm (a-x)]
      exact mul_le_mul_of_nonneg_right (bound m le_rfl hn) (sub_nonneg.mpr xa)
    have ly : |gridCell M C j q n y - scaled M C j q n| ≤ B * (y-b) := by
      rw [← gridCell_left hM.ne' j n q, gridCell_difference hM.ne', abs_mul]
      change |y-b| * |scaled M C (j+1) q n| ≤ _
      rw [abs_of_nonneg (sub_nonneg.mpr by'), mul_comm (y-b)]
      exact mul_le_mul_of_nonneg_right (bound n hn le_rfl) (sub_nonneg.mpr by')
    have step : ((n-(m+1) : ℕ) : ℝ) / M = b-a := by
      dsimp [a,b]
      rw [Nat.cast_sub mn, sub_div]
    have eqL : (m+1) + (n-(m+1)) = n := by omega
    have mid : |scaled M C j q n - scaled M C j q (m+1)| ≤ B * (b-a) := by
      have bk (i : ℕ) (hi : i ∈ Finset.range (n-(m+1))) :
          |scaled M C (j+1) q ((m+1)+i)| ≤ B := by
        have h := Finset.mem_range.mp hi
        exact bound ((m+1)+i) (by omega) (by omega)
      have hh := scaled_grid_lipschitz hM j (m+1) (n-(m+1)) q bk
      rwa [eqL, mul_div_assoc, step] at hh
    let A := gridCell M C j q n y - scaled M C j q n
    let D := scaled M C j q n - scaled M C j q (m+1)
    let T := scaled M C j q (m+1) - gridCell M C j q m x
    have eqSum : gridCell M C j q n y - gridCell M C j q m x = (A+D)+T := by
      dsimp [A,D,T]
      ring
    rw [eqSum]
    calc
      _ ≤ |A+D| + |T| := abs_add_le ..
      _ ≤ (|A| + |D|) + |T| := add_le_add (abs_add_le ..) le_rfl
      _ ≤ (B*(y-b) + B*(b-a)) + B*(a-x) := add_le_add (add_le_add ly mid) lx
      _ = _ := by ring

#print axioms interpolation_modulus

end KiwiLean.R404
