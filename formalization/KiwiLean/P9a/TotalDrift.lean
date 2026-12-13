import KiwiLean.P9a.ShiftedBound

/-! The auxiliary total-count exponent propagated by polynomial-width slicing. -/
namespace KiwiLean.P9a
noncomputable section

def drift (m j : ℝ) := 1 - (2*m/(m+1))/j
def saving (d : ℝ) := 1/(d+1)^3

variable {m j : ℝ}

theorem drift_start (hm : 1 ≤ m) : drift m m = exponent m := by
  unfold drift exponent
  field_simp

theorem drift_range (hm : 1 ≤ m) (hj : m ≤ j) :
    0 ≤ drift m j ∧ drift m j ≤ 1 ∧ 1-drift m j ≤ 2/m := by
  have hp : 0 < m := by linarith
  have hj' : 0 < j := by linarith
  have hh : 2*m/(m+1) ≤ m := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have he : 2*m/(m+1) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  unfold drift
  rw [sub_sub_cancel]
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ hj').mpr (by linarith)), sub_le_self _ (by positivity),
    div_le_div₀ (by norm_num) he hp hj⟩

theorem drift_step (hm : 1 ≤ m) (hj : m ≤ j) :
    1/(j+1) * (1-drift m j) + drift m j = drift m (j+1) := by
  have hj' : 0 < j := by linarith
  unfold drift
  field_simp
  ring

theorem drift_gap (hm : 1 ≤ m) (hj : m ≤ j) (hD : j+1 ≤ 2*m) :
    drift m j + saving (j+1) ≤ exponent (j+1) := by
  have hp : 0 < m := by linarith
  have hj' : 0 < j := by linarith
  rw [add_comm, ← le_sub_iff_add_le]
  have he : exponent (j+1) - drift m j =
      (2*(2*m-j))/((m+1)*j*(j+1+1)) := by
    unfold exponent drift
    field_simp
    ring
  rw [he, saving]
  have hb : (m+1)*j*(j+1+1) ≤ (j+1+1)^3 := by
    rw [pow_succ, sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith) (by linarith) hj'.le (by positivity)) (by positivity)
  exact div_le_div₀ (by linarith) (by linarith) (by positivity) hb

theorem width_cost_step {W L : ℝ} (hm : 1 ≤ m) (hj : m ≤ j) (hW : 1 ≤ W)
    (hL : 0 < L) :
    (W*L^(1/(j+1)))^(1-drift m j) * L^drift m j ≤ W^(2/m) * L^drift m (j+1) := by
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hL.le, mul_assoc,
    ← Real.rpow_add hL, drift_step hm hj]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hW (drift_range hm hj).2.2) (by positivity)

#print axioms drift_gap
#print axioms width_cost_step
end
end KiwiLean.P9a
