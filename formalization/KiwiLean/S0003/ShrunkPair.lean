import KiwiLean.S0003.ExtraGroups

/-! Transport a relative two-ball capacity increment to the corrected
radius used for the covering sandwich. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Green
open Real Polar

def shrunkRadius (r u ζ : ℝ) := r * (1-ζ/u)
def scaledDist (r u s : ℝ) := u * min (s/r) 1
def gainRate (d : ℕ) (c : ℝ) := (1/2 : ℝ)^(d-2) * c

variable {d : ℕ} {u ζ r s κ c : ℝ}

lemma gainRate_pos (d : ℕ) (cp : 0 < c) : 0 < gainRate d c := by
  unfold gainRate
  positivity

lemma scaled_ball (d : ℕ) (κ r ζ : ℝ) (up : 0 < u) :
    κ * r^(d-2) * (baseCost d u ζ / u) = κ * shrunkRadius r u ζ ^ (d-2) := by
  unfold baseCost shrunkRadius
  rw [mul_div_cancel_right₀ _ up.ne',mul_pow,mul_assoc]

lemma shrunk_bounds (rp : 0 < r) (up : 0 < u) (zp : 0 ≤ ζ) (uz : 2*ζ ≤ u) :
    0 < shrunkRadius r u ζ ∧ shrunkRadius r u ζ ≤ r ∧ 1/2 ≤ 1-ζ/u := by
  have B : ζ/u ≤ 1/2 := (div_le_iff₀ up).mpr (by linarith)
  exact ⟨mul_pos rp (by linarith),mul_le_of_le_one_right rp.le
    (sub_le_self _ (div_nonneg zp up.le)),by linarith⟩

theorem scaled_pair (d : ℕ) (rp : 0 < r) (kp : 0 < κ) (up : 0 < u)
    (zp : 0 ≤ ζ) (uz : 2*ζ ≤ u) (cp : 0 < c) (sn : 0 ≤ s) :
    κ * r^(d-2) * (baseCost d u ζ / u + gainRate d c * scaledDist r u s / u) ≤
      κ * shrunkRadius r u ζ ^ (d-2) * (1+c*min (s/shrunkRadius r u ζ) 1) := by
  obtain ⟨p,h,b⟩ := shrunk_bounds rp up zp uz
  rw [mul_add,scaled_ball d κ r ζ up,mul_add _ 1,mul_one]
  apply add_le_add_right
  have B := mul_le_mul_of_nonneg_left
    (min_le_min (div_le_div_of_nonneg_left sn p h) (le_refl (1:ℝ))) cp.le
  have E := mul_le_mul (pow_le_pow_left₀ (by norm_num) b (d-2)) B
    (show 0 ≤ c * min (s/r) 1 from mul_nonneg cp.le
      (le_min (div_nonneg sn rp.le) zero_le_one))
    (pow_nonneg (by linarith : 0 ≤ 1-ζ/u) _)
  convert mul_le_mul_of_nonneg_left E (show 0 ≤ κ*r^(d-2) by positivity) using 1
  · unfold gainRate scaledDist
    field_simp
  unfold shrunkRadius
  rw [mul_pow]
  ring

end KiwiLean.S0003.Green
