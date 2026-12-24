import KiwiLean.R411.HalfLineKernel
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-! A rational lower bound on the first-test factor via sine concavity. -/
namespace KiwiLean.R411
open Real Set
variable {n : ℕ}

private theorem grid_angle_mem {j : ℕ} (hj : 0 < j) (hn : j ≤ n) :
    ang n j ∈ Ioo (0:ℝ) π := by
  have n0 : 0 < n := by omega
  have H : ang n j ≤ ang n n := by
    unfold ang
    gcongr
  rw [ang_self n0] at H
  exact ⟨by unfold ang; positivity, H.trans_lt (by linarith [Real.pi_pos])⟩

private theorem grid_sin_pos {j : ℕ} (hj : 0 < j) (hn : j ≤ n) :
    0 < Real.sin (ang n j) := sin_pos_of_mem_Ioo (grid_angle_mem hj hn)

private theorem grid_step {j : ℕ} (hj : 0 < j) (hn : j+1 ≤ n) :
    Real.sin (ang n (j+1)) / Real.sin (ang n j) ≤ 1 + 1 / (j:ℝ) := by
  let t := (j:ℝ) / ((j:ℝ)+1)
  have ht : 0 < t := by unfold t; positivity
  have hu : t ≤ 1 := (div_le_one (by positivity : 0 < (j:ℝ)+1)).mpr (by linarith)
  have h := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl,Real.pi_pos.le⟩
    (Ioo_subset_Icc_self (grid_angle_mem (Nat.succ_pos j) hn)) (sub_nonneg.mpr hu) ht.le
    (sub_add_cancel 1 t)
  have eq : t * ang n (j+1) = ang n j := by
    unfold t ang
    push_cast
    field_simp
  simp only [smul_eq_mul, sin_zero, mul_zero, zero_add, eq] at h
  rw [div_le_iff₀ (grid_sin_pos hj (by omega : j ≤ n))]
  have et : 1 + 1/(j:ℝ) = t⁻¹ := by unfold t; field_simp
  rw [et, ← div_eq_inv_mul]
  exact (le_div_iff₀ ht).mpr (by rwa [mul_comm])

private theorem coeff_ratio {j : ℕ} (hj : j < n) :
    coeff n j / coeff n (j+1) = Real.sin (ang n (j+1)) / Real.sin (ang n (n-j)) := by
  have h : Real.sin (ang n (n-j)) = Real.cos (ang n j) := by
    have e : ang n (n-j) = π/2 - ang n j := by
      rw [← ang_self (by omega : 0 < n)]
      unfold ang
      rw [Nat.cast_sub hj.le, sub_mul]
    rw [e, sin_pi_div_two_sub]
  rw [div_eq_div_iff (coeff_pos hj).ne'
    (grid_sin_pos (by omega : 0 < n-j) (by omega : n-j ≤ n)).ne', h,
    mul_comm (Real.sin _), coeff_step hj]

theorem first_test_ratio {k : ℕ} (hk : 0 < k) (hn : k < n) :
    (coeff n k / coeff n (k+1)) / (coeff n (k-1) / coeff n k) ≤
      (1 + 1/(k:ℝ)) * (1 + 1/((n-k:ℕ):ℝ)) := by
  have hr := coeff_ratio (by omega : k-1 < n)
  rw [Nat.sub_add_cancel hk, show n-(k-1)=n-k+1 by omega] at hr
  rw [coeff_ratio hn, hr, div_div_div_comm]
  have hs := grid_sin_pos hk hn.le
  have ht := grid_sin_pos (by omega : 0 < n-k) (by omega : n-k ≤ n)
  have hu := grid_sin_pos (by omega : 0 < n-k+1) (by omega : n-k+1 ≤ n)
  rw [div_div_eq_mul_div, mul_div_assoc]
  exact mul_le_mul (grid_step hk hn) (grid_step (by omega : 0 < n-k) (by omega))
    (div_nonneg hu.le ht.le) (by positivity)


/-- The factor on the right of (17) is at least this rational expression
for r = n−k. -/
def rationalFactor (k r : ℕ) : ℚ :=
  (36/25) * (1 / (1 + (1 + 1/(k:ℚ)) * (1 + 1/(r:ℚ)) / 2) - 1/3)

theorem rationalFactor_le {k : ℕ} (hk : 0 < k) (hn : k < n) :
    (rationalFactor k (n-k) : ℝ) ≤
      1.44 * (1 / (1 + (coeff n k / coeff n (k+1)) / (2*(coeff n (k-1) / coeff n k))) - 1/3) := by
  have ha := coeff_pos (by omega : k - 1 ≤ n)
  have hb := coeff_pos hn.le
  have hc := coeff_pos hn
  unfold rationalFactor
  push_cast
  rw [show (36:ℝ)/25 = 1.44 by norm_num]
  gcongr 1.44 * (1 / (1 + ?_) - 1/3)
  rw [mul_comm (2:ℝ), ← div_div]
  exact div_le_div_of_nonneg_right (first_test_ratio hk hn) (by norm_num)

#print axioms first_test_ratio
#print axioms rationalFactor_le
end KiwiLean.R411
