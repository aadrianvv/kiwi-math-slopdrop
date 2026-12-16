import KiwiLean.R404.DyadicLocalBound

/-! # Outside-window summation when the terminal shell has the power envelope -/

set_option autoImplicit false
noncomputable section

open Finset
namespace KiwiLean.R404

theorem dyadic_tail_of_terminal_envelope {R v d D a C Ctop : ℝ} (j N : ℕ)
    (hR : 0 < R) (hv : 0 < v) (hD : 0 ≤ D)
    (gap : 0 < d * D - (a + d * (1+j))) (hC : 0 ≤ C)
    (hCtop : 0 ≤ Ctop) (shell : ℕ → ℝ) (last total : ℝ)
    (decomposition : total = (∑ k ∈ range N, shell k) + last)
    (small : ∀ k ∈ range N, let r := R * (1/2 : ℝ)^k
      |shell k| ≤ C * r ^ (-(a + d * (1+j))) * min 1 ((r ^ d / v)^D))
    (large : |last| ≤ Ctop * R ^ (-(a + d * (1+j))) * min 1 ((R ^ d / v)^D)) :
    |total| ≤
      (C * (1 - (1/2 : ℝ) ^ (d * D - (a + d * (1+j))))⁻¹ + Ctop) *
        R ^ (-(a + d * (1+j))) * (R ^ d / v)^D := by
  let δ : ℝ := v / R^d
  let s : ℝ := (R^d/v)^D
  let β : ℝ := a + d*(1+j)
  have hRd : 0 < R^d := Real.rpow_pos_of_pos hR _
  have hδ : 0 < δ := div_pos hv hRd
  have hβ : 0 ≤ R^(-β) := Real.rpow_nonneg hR.le _
  have hδR : δ * R^d = v := div_mul_cancel₀ _ hRd.ne'
  have hδs : (δ^D)⁻¹ = s := by
    dsimp [δ,s]
    rw [← Real.inv_rpow (by positivity), inv_div]
  have hlast : |last| ≤ (Ctop*s) * R^(-β) := by
    calc
      _ ≤ Ctop * R^(-β) * min 1 s := large
      _ ≤ Ctop * R^(-β) * s :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg hCtop hβ)
      _ = _ := by ring
  refine (eq10_of_eq9 j N hR hδ hδR.le hD gap hC shell last total decomposition small hlast).trans_eq ?_
  rw [div_eq_mul_inv, hδs]
  change (C*s*(1-(1/2:ℝ)^(d*D-β))⁻¹+Ctop*s)*R^(-β) =
    (C*(1-(1/2:ℝ)^(d*D-β))⁻¹+Ctop)*R^(-β)*s
  ring

/-- The window coordinate is `(v/R^d)^σ`. One power-envelope estimate
of order at least `η + σ H` supplies the bound with weight order `H`. -/
theorem weighted_tail_of_scale {R v d D η σ H A total : ℝ}
    (hR : 0 < R) (hv : 0 < v) (hvol : R^d ≤ v) (hH : 0 ≤ H) (hσ : 0 < σ)
    (hA : 0 ≤ A) (hD : η + σ*H ≤ D)
    (hbound : |total| ≤ A * R ^ (-(d*η)) * (R ^ d / v)^D) :
    v^η * |total| ≤
      (2:ℝ)^H * A * (1+(v/R^d)^σ)^(-H) := by
  let z : ℝ := v/R^d
  let x : ℝ := z^σ
  have hRd : 0 < R^d := Real.rpow_pos_of_pos hR _
  have hz : 1 ≤ z := (le_div_iff₀ hRd).2 (by simpa only [one_mul] using hvol)
  have hz0 : 0 ≤ z := zero_le_one.trans hz
  have hx : 1 ≤ x := Real.one_le_rpow hz hσ.le
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hscale : v^η * R^(-(d*η)) = z^η := by
    rw [show -(d*η) = d*(-η) by ring, Real.rpow_mul hR.le, Real.rpow_neg hRd.le]
    dsimp [z]
    rw [Real.div_rpow hv.le hRd.le, div_eq_mul_inv]
  have hrev : (R^d/v)^D = z^(-D) := by
    dsimp [z]
    rw [Real.rpow_neg_eq_inv_rpow, inv_div]
  have hzpow : z^(η-D) ≤ x^(-H) := by
    dsimp [x]
    rw [← Real.rpow_mul hz0]
    exact Real.rpow_le_rpow_of_exponent_le hz (by linarith only [hD])
  have hplus : x^(-H) ≤ (2:ℝ)^H*(1+x)^(-H) := by
    have H₁ : 0 < 1+x := by positivity
    have H₂ : 1+x ≤ 2*x := by linarith only [hx]
    have Hp := Real.rpow_le_rpow_of_nonpos H₁ H₂ (neg_nonpos.mpr hH)
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hx0.le, Real.rpow_neg (by norm_num : (0:ℝ)≤2)] at Hp
    exact (inv_mul_le_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _)).mp Hp
  calc
    _ ≤ v^η * (A * R^(-(d*η)) * (R^d/v)^D) :=
      mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hv.le _)
    _ = A * z^(η-D) := by
      rw [hrev, sub_eq_add_neg, Real.rpow_add (zero_lt_one.trans_le hz), ← hscale]
      ring
    _ ≤ A * x^(-H) := mul_le_mul_of_nonneg_left hzpow hA
    _ ≤ _ := (mul_le_mul_of_nonneg_left hplus hA).trans_eq (by ring)

#print axioms dyadic_tail_of_terminal_envelope
#print axioms weighted_tail_of_scale

end KiwiLean.R404
