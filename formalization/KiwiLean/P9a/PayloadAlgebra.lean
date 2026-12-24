import KiwiLean.P9a.ShiftedBound

/-! Scale elimination in the shell inequality. -/
namespace KiwiLean.P9a.Geometry
noncomputable section

variable {d : ℕ} {Y V L κ s R B : ℝ}

theorem payload_radius (hd : 1 ≤ d) (hR : 0 < R) (hR' : R ≤ 1) (hs : 0 < s)
    (hL : 0 < L) (hB : 1 ≤ B) (hV : 0 < V) (hk : 0 ≤ κ) (hv : V ≤ (d:ℝ)^d * κ)
    (he : Y*V = B*L*(d*s/R*(s^d*κ))) :
    (d*s/R)^2 ≤ ((d:ℝ)^2/R)^2 * (Y/L) ^ (2/((d:ℝ)+1)) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hh : s/d ≤ B * (d*s/R) := by
    refine (div_le_self hs.le hd').trans ?_
    have h₁ : s ≤ (d:ℝ)*s/R := by
      rw [le_div_iff₀ hR]
      exact (mul_le_of_le_one_right hs.le hR').trans (le_mul_of_one_le_left hs.le hd')
    exact h₁.trans (le_mul_of_one_le_left (by positivity) hB)
  have hc : (s/d)^(d+1) ≤ Y/L := by
    rw [le_div_iff₀ hL]
    apply (mul_le_mul_iff_left₀ hV).mp
    rw [he, mul_assoc]
    calc
      _ ≤ (s/d)^(d+1) * (L * ((d:ℝ)^d * κ)) := by gcongr
      _ = (s/d) * (L * (s^d*κ)) := by
        rw [pow_succ, div_pow]
        field_simp
      _ ≤ B * (d*s/R) * (L * (s^d*κ)) := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = _ := by ring
  have hi := Real.rpow_le_rpow (by positivity) hc
    (show 0 ≤ (((d+1 : ℕ):ℝ))⁻¹ by positivity)
  rw [Real.pow_rpow_inv_natCast (by positivity) (Nat.succ_ne_zero d), Nat.cast_succ] at hi
  have hp := mul_le_mul_of_nonneg_left hi (show 0 ≤ (d:ℝ)^2/R by positivity)
  rw [show (d:ℝ)^2/R*(s/d) = d*s/R by field_simp] at hp
  refine (pow_le_pow_left₀ (by positivity) hp 2).trans_eq ?_
  have hYL : 0 ≤ Y/L := le_trans (by positivity) hc
  rw [mul_pow, ← Real.rpow_mul_natCast hYL, Nat.cast_ofNat, div_eq_mul_inv (2:ℝ), mul_comm _ 2]

theorem payload_move {X C a : ℝ} (hR : 0 < R) (hs : 0 < s)
    (hL : 0 < L) (hB : 1 ≤ B) (hV : 0 < V) (hk : 0 < κ)
    (he : Y*V = B*L*(d*s/R*(s^d*κ)))
    (hx : X * (s^d*κ) ≤ C * Y^a * (d*(3*s/R) * (Real.exp 1*V))) :
    X*Y ≤ (3 * Real.exp 1 * B * C) * Y^a * L * (d*s/R)^2 := by
  apply (mul_le_mul_iff_left₀ (show 0 < V*(s^d*κ) by positivity)).mp
  calc
    _ = X*(s^d*κ)*(Y*V) := by ring
    _ = X*(s^d*κ)*(B*L*(d*s/R*(s^d*κ))) := by rw [he]
    _ ≤ C * Y^a * (d*(3*s/R) * (Real.exp 1*V)) * (B*L*(d*s/R*(s^d*κ))) :=
      mul_le_mul_of_nonneg_right hx (by positivity)
    _ = _ := by ring

theorem payload_bound {X C a δ : ℝ} (hd : 1 ≤ d) (hR : 0 < R) (hR' : R ≤ 1)
    (hs : 0 < s) (hL : 0 < L) (hB : 1 ≤ B) (hV : 0 < V) (hk : 0 < κ)
    (hv : V ≤ (d:ℝ)^d * κ) (hY : 1 ≤ Y)
    (he : Y*V = B*L*(d*s/R*(s^d*κ))) (hC : 0 ≤ C)
    (ha : a+δ ≤ exponent d)
    (hx : X * (s^d*κ) ≤ C * Y^a * (d*(3*s/R) * (Real.exp 1*V))) :
    X ≤ 3 * Real.exp 1 * B * C * ((d:ℝ)^2/R)^2 * L^exponent d * Y^(-δ) := by
  have hY' : 0 < Y := by linarith
  apply (mul_le_mul_iff_left₀ hY').mp
  refine (payload_move hR hs hL hB hV hk he hx).trans ?_
  refine (mul_le_mul_of_nonneg_left (payload_radius hd hR hR' hs hL hB hV hk.le hv he)
    (by positivity : 0 ≤ 3 * Real.exp 1 * B * C * Y^a * L)).trans ?_
  let t := 2 / ((d:ℝ)+1)
  have hj : Y^(a+t) ≤ Y^(-δ+1) := by
    apply Real.rpow_le_rpow_of_exponent_le hY
    change a + δ ≤ 1-t at ha
    linarith
  rw [Real.rpow_add hY', Real.rpow_add hY', Real.rpow_one] at hj
  rw [Real.div_rpow hY'.le hL.le, exponent, Real.rpow_sub hL, Real.rpow_one]
  change _ ≤ 3 * Real.exp 1 * B * C * ((d:ℝ)^2/R)^2 * (L/L^t) * Y^(-δ) * Y
  have hh := mul_le_mul_of_nonneg_left hj
    (show 0 ≤ 3 * Real.exp 1 * B * C * ((d:ℝ)^2/R)^2 * (L/L^t) by positivity)
  unfold t at *
  convert hh using 1 <;> ring

#print axioms payload_bound
end
end KiwiLean.P9a.Geometry
