import KiwiLean.R411.RationalReference
import KiwiLean.R411.SecondEndpoint

/-! # Rational enclosures for the quantities in the fractional test

The inputs `d, p, v` are rational witnesses for an upper bound on `√Δ`
and lower bounds on `√(2n/π-1.5z)` and `√z`, respectively. Their
validity is checked by rational inequalities.
-/

namespace KiwiLean.R411

open Real Spline

variable {m n k : ℕ} {z d p v : ℚ}

def ratioLower (m n k : ℕ) := sineLower m n k / sineUpper m n (n-k+1)
def ratioUpper (m n k : ℕ) := sineUpper m n k / sineLower m n (n-k+1)

def fUpper (n : ℕ) (p : ℚ) := (1/piLower) * (2.78 / p + 2.3 / n)
def gUpper (n : ℕ) (z v : ℚ) := min (1/v) (n / (piLower * (n-1 : ℚ) * (z*v)))
def jetCorrection (d : ℚ) := 1 - 4*d/piLower

private theorem piLower_pos : (0 : ℝ) < piLower := by norm_num [piLower]

theorem coeff_ratio_bounds (hk : 0 < k) (hi : k ≤ n)
    (hden : 0 < sineLower m n (n-k+1)) :
    0 ≤ (ratioLower m n k : ℝ) ∧
    (ratioLower m n k : ℝ) ≤ coeff n (k-1) / coeff n k ∧
    coeff n (k-1) / coeff n k ≤ (ratioUpper m n k : ℝ) := by
  have hn : 0 < n := by omega
  have hki : n-k+1 ≤ n := by omega
  have hco : Real.sin (ang n (n-k+1)) = Real.cos (ang n (k-1)) := by
    have he : ang n (n-k+1) = π/2 - ang n (k-1) := by
      rw [show n-k+1 = n-(k-1) by omega, ← ang_self hn]
      unfold ang
      rw [Nat.cast_sub (by omega : k-1 ≤ n), sub_mul]
    rw [he, Real.sin_pi_div_two_sub]
  have hs := grid_sine_positive hn hki (by omega)
  have he : coeff n (k-1) / coeff n k =
      Real.sin (ang n k) / Real.sin (ang n (n-k+1)) := by
    rw [div_eq_div_iff (coeff_pos hi).ne' hs.ne', hco]
    have h := coeff_step (n := n) (i := k-1) (by omega)
    rw [Nat.sub_add_cancel hk] at h
    exact h.symm.trans (mul_comm _ _)
  rw [he, ratioLower, ratioUpper, Rat.cast_div, Rat.cast_div]
  have ha := grid_sine_bounds hn hi m
  have hb := grid_sine_bounds hn hki m
  have h : 0 ≤ (sineLower m n k : ℝ) := by unfold sineLower; positivity
  have hl : 0 < (sineLower m n (n-k+1) : ℝ) := by exact_mod_cast hden
  exact ⟨div_nonneg h (hs.le.trans hb.2),
    (div_le_div_of_nonneg_left h hs hb.2).trans (div_le_div_of_nonneg_right ha.1 hs.le),
    (div_le_div_of_nonneg_left (h.trans ha.1) hl hb.1).trans
      (div_le_div_of_nonneg_right ha.2 hl.le)⟩

theorem fractionalF_upper (hp : 0 < p) (hcheck : p^2 ≤ 2*n/piUpper - 1.5*z) :
    fractionalF n z ≤ (fUpper n p : ℝ) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hu : (p : ℝ)^2 ≤ 2*n/(piUpper : ℝ) - 1.5*z := by
    have he := (Rat.cast_le (K := ℝ)).mpr hcheck
    push_cast at he
    norm_num at he ⊢
    exact he
  have hle : (p : ℝ) ≤ √(2*n/π - 1.5*z) :=
    Real.le_sqrt_of_sq_le (hu.trans (sub_le_sub (div_le_div_of_nonneg_left (by positivity) pi_pos piUpper_gt.le) le_rfl))
  unfold fractionalF fUpper
  push_cast
  have hl := piLower_pos
  gcongr
  exact piLower_lt.le

theorem fractionalG_upper (hn : 1 < n) (hz : 0 < z) (hv : 0 < v) (hcheck : v^2 ≤ z) :
    fractionalG n z ≤ (gUpper n z v : ℝ) := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hz' : (0 : ℝ) < z := by exact_mod_cast hz
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have hle : (v : ℝ) ≤ √(z : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast hcheck)
  have hl := piLower_pos
  have hh : 0 < (n : ℝ)-1 := sub_pos.mpr hn'
  unfold fractionalG gUpper
  rw [Rat.cast_min, show (3/2 : ℝ) = 1+1/2 by norm_num, Real.rpow_add hz',
    Real.rpow_one, ← Real.sqrt_eq_rpow]
  push_cast
  gcongr
  exact piLower_lt.le

theorem jetCorrection_le (hk : 0 < k) (hi : k+1 ≤ n) (hz : 0 < z)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hr : 0 < sineLower m n (n-k+1))
    (hs : 0 < sineLower m n (n-(k+1)+1))
    (hcheck : z * (ratioUpper m n (k+1) - ratioLower m n k) ≤
      d^2 * (1 + z * ratioUpper m n (k+1))) :
    let R := coeff n (k-1) / coeff n k
    let S := coeff n k / coeff n (k+1)
    (jetCorrection d : ℝ) ≤ 1 - 4 * √((z:ℝ)*(S-R)/(1+z*S)) / π := by
  let R := coeff n (k-1) / coeff n k
  let S := coeff n k / coeff n (k+1)
  have hd0 : (0 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (d : ℝ) ≤ 1 := by exact_mod_cast hd'
  have hz0 : (0 : ℝ) < z := by exact_mod_cast hz
  have hrl : (ratioLower m n k : ℝ) ≤ R := (coeff_ratio_bounds hk (by omega) hr).2.1
  have hsu : S ≤ (ratioUpper m n (k+1) : ℝ) := (coeff_ratio_bounds (by omega) hi hs).2.2
  have hs0 : 0 < S := div_pos (coeff_pos (by omega)) (coeff_pos hi)
  have he : (z : ℝ) * ((ratioUpper m n (k+1) : ℝ) - ratioLower m n k) ≤
      (d : ℝ)^2 * (1 + z * (ratioUpper m n (k+1) : ℝ)) := by exact_mod_cast hcheck
  have hle : √((z:ℝ)*(S-R)/(1+z*S)) ≤ (d : ℝ) := by
    rw [Real.sqrt_le_iff, div_le_iff₀ (by positivity : 0 < 1+(z:ℝ)*S)]
    refine ⟨hd0, ?_⟩
    have h1 : 0 ≤ 1-(d:ℝ)^2 := by nlinarith
    linarith only [he, mul_le_mul_of_nonneg_left hrl hz0.le,
      mul_le_mul_of_nonneg_left hsu (mul_nonneg hz0.le h1)]
  unfold jetCorrection
  push_cast
  apply sub_le_sub_left
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num)) pi_pos.le).trans
    (div_le_div_of_nonneg_left (by positivity) piLower_pos piLower_lt.le)

#print axioms coeff_ratio_bounds
#print axioms fractionalF_upper
#print axioms fractionalG_upper
#print axioms jetCorrection_le

end KiwiLean.R411
