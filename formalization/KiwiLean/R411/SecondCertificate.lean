import KiwiLean.R411.RationalFractional
import KiwiLean.R411.SecondTestTheorem

/-! # Exact rational comparisons using the fractional test

Raise both sides to order `2n` to remove every fractional power. A successful
rational comparison yields an admissible function with a strict jet bound.
-/

namespace KiwiLean.R411

open Real Spline

private theorem clear_fractional_powers {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    {A F G q B R C : ℝ} (ha : 0 < A) (hf : 0 < F) (hg : 0 < G)
    (hb : 0 ≤ B) (hr : 0 ≤ R) (hc : 0 ≤ C)
    (h : B * (√R * C / (A^(3/2 : ℝ) * F^(1-(k:ℝ)/n) * G^((k:ℝ)/n))) ≤ q) :
    (B^n)^2 * (R*C^2)^n ≤ (q^n * F^(n-k) * G^k)^2 * (A^3)^n := by
  have hn' : 0 < (n : ℝ) := by positivity
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h
  have hp := pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) h n) 2
  have h1 : (F^(1-(k:ℝ)/n))^n = F^(n-k) := by
    rw [← Real.rpow_mul_natCast hf.le, sub_mul, div_mul_cancel₀ _ hn'.ne', one_mul,
      ← Nat.cast_sub hk, Real.rpow_natCast]
  have h2 : (G^((k:ℝ)/n))^n = G^k := by
    rw [← Real.rpow_mul_natCast hg.le, div_mul_cancel₀ _ hn'.ne', Real.rpow_natCast]
  have h3 : ((A^(3/2 : ℝ))^n)^2 = (A^3)^n := by
    rw [← pow_mul, mul_comm n 2, pow_mul, ← Real.rpow_mul_natCast ha.le]
    norm_num
  have he : ((√R * C)^n)^2 = (R*C^2)^n := by
    rw [← pow_mul, mul_comm n 2, pow_mul, mul_pow, Real.sq_sqrt hr]
  rw [mul_pow B, mul_pow (B^n), he, mul_pow q, mul_pow _ (G^((k:ℝ)/n)) n,
    mul_pow (A^(3/2 : ℝ)), h1, h2] at hp
  refine hp.trans_eq ?_
  rw [← h3]
  ring

/-- All numerical premises are comparisons of natural or rational numbers.
The witnesses `p,v,d` bracket the only three remaining square roots. -/
theorem second_test_certificate {m n k : ℕ} {q z d p v : ℚ}
    (hn : 11 ≤ n) (hk : 0 < k) (hi : k+1 < n)
    (hz : 0 < z) (hu : z ≤ 1.5) (hq : 0 ≤ q)
    (hp : 0 < p) (hp' : p^2 ≤ 2*n/piUpper - 1.5*z)
    (hv : 0 < v) (hv' : v^2 ≤ z)
    (hr : 0 < sineLower m n (n-k+1)) (hs : 0 < sineLower m n (n-(k+1)+1))
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hc : 0 ≤ jetCorrection d)
    (hdelta : z * (ratioUpper m n (k+1) - ratioLower m n k) ≤
      d^2 * (1 + z * ratioUpper m n (k+1)))
    (hcheck : (q^n * fUpper n p ^ (n-k) * gUpper n z v ^ k)^2 *
        ((1+z*ratioUpper m n k)^3)^n <
      (referencePowerFloor m n k)^2 * (ratioLower m n k * jetCorrection d ^ 2)^n) :
    ∃ f : ℝ → ℝ, Admissible n f ∧ (q : ℝ) < |iteratedDeriv k f 0| / D n k := by
  have hn' : 0 < n := by omega
  have hk' : k ≤ n := by omega
  have hz0 : (0 : ℝ) < z := by exact_mod_cast hz
  have hu0 : (z : ℝ) ≤ 1.5 := by
    have hh := (Rat.cast_le (K := ℝ)).mpr hu
    norm_num at hh ⊢
    exact hh
  obtain ⟨f, hf, he⟩ := second_test_theorem hn hk hi hz0 hu0
  rw [chebyshev_endpoint hn' hk'] at he
  refine ⟨f, hf, lt_of_lt_of_le ?_ he⟩
  let R := coeff n (k-1) / coeff n k
  let S := coeff n k / coeff n (k+1)
  let C := 1 - 4 * √((z:ℝ)*(S-R)/(1+z*S)) / π
  have hR : 0 < R := div_pos (coeff_pos (by omega)) (coeff_pos hk')
  have hq0 : (0 : ℝ) ≤ q := by exact_mod_cast hq
  have hf0 := fractionalF_pos hn' z
  have hg0 := fractionalG_pos (n := n) (by omega) hz0
  have hc0 : (0 : ℝ) ≤ jetCorrection d := by exact_mod_cast hc
  have hl : (jetCorrection d : ℝ) ≤ C := jetCorrection_le hk hi.le hz hd hd' hr hs hdelta
  have href : 0 ≤ (referencePowerFloor m n k : ℝ) := by
    have hh := (coeffFloor_bounds hn' hk' m).1
    rw [referencePowerFloor, Rat.cast_mul, Rat.cast_pow, Rat.cast_pow, Rat.cast_div]
    unfold dRatio sigmaRatio
    positivity
  have hb := referencePowerFloor_le hn' hk' m
  have hratio := coeff_ratio_bounds hk hk' hr
  have hfl := fractionalF_upper hp hp'
  have hgl := fractionalG_upper (n := n) (by omega) hz hv hv'
  have hK := (Rat.cast_lt (K := ℝ)).mpr hcheck
  push_cast at hK
  by_contra! h
  have ht := clear_fractional_powers hn' hk' (A := 1 + (z:ℝ)*R) (by positivity)
    hf0 hg0 (reference_pos hk' hn').le hR.le (hc0.trans hl) h
  apply hK.not_ge
  refine le_trans ?_ (ht.trans ?_)
  · have hrl := hratio.1
    have hrr : (ratioLower m n k : ℝ) ≤ R := hratio.2.1
    gcongr
  · have hru : R ≤ (ratioUpper m n k : ℝ) := hratio.2.2
    have hfu := hf0.trans_le hfl
    have hgu := hg0.trans_le hgl
    have hro := hR.trans_le hru
    gcongr

#print axioms second_test_certificate

end KiwiLean.R411
