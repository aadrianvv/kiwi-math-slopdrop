import KiwiLean.R411.HalfReference
import KiwiLean.R411.HalfRatios
import KiwiLean.R411.QuarterFractional

/-! # A uniform exponential endpoint bound in the first half of the orders -/
namespace KiwiLean.R411.Half
open Real Middle Spline

variable {n k : ℕ}

theorem fractional_lower (hn : 100 ≤ n) (hk : 0 < k) (hu : 2*k ≤ n) :
    0.34*Real.exp (-0.083*k) ≤ reference n k * secondFactor n k 0.1 := by
  let R := coeff n (k-1) / coeff n k
  let S := coeff n k / coeff n (k+1)
  let a := (k:ℝ)/n
  let C := 1-4*√(0.1*(S-R)/(1+0.1*S))/π
  let A := (1+0.1*R)^(3/2:ℝ)
  let B := fractionalF n 0.1 ^ (1-a) * fractionalG n 0.1 ^ a
  let X := (√(n:ℝ))^a
  have hn' : 0 < n := by omega
  have hr : 0 < R := div_pos (coeff_pos (by omega)) (coeff_pos (by omega))
  have hs : 1.14*√(k:ℝ) ≤ √R * √(n:ℝ) := by
    rw [← Real.sqrt_mul hr.le]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have hl : 1.3 * (k:ℝ) ≤ R * n := (small_ratio_bounds hn hu hk).1
    linarith
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by
    have := fractionalF_pos hn' 0.1
    have := fractionalG_pos (n := n) (by omega) (by norm_num : (0:ℝ) < 0.1)
    unfold B
    positivity
  have hx : 0 < X := by unfold X; positivity
  have h1 : A ≤ 1.25 := fractional_power hn hu hk
  have h2 : B * √(n:ℝ) ≤ 1.19 * 1.01^k * X := Quarter.power_bound hn (by omega)
  have h3 : 0.92 ≤ C := small_correction hn hu hk
  have h4 : 0.49 * Real.exp (-0.073*H n k) * X ≤ reference n k * √(k:ℝ) :=
    scaled_reference hk hu
  have h7 := reference_pos (show k ≤ n by omega) hn'
  have h8 : 0 < C := by linarith
  have h9 : Real.exp (-0.083*k) * 1.01^k ≤ Real.exp (-0.073*H n k) := by
    have he : 1.01 ≤ Real.exp 0.01 := by linarith [Real.add_one_le_exp (0.01:ℝ)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) he k)
      (Real.exp_pos _).le).trans ?_
    rw [←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp]
    have hm : H n k ≤ k := by
      unfold H
      exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (sq_nonneg _))
    linarith
  change _ ≤ reference n k * (√R * C / (A * fractionalF n 0.1^(1-a) * fractionalG n 0.1^a))
  rw [mul_assoc A, ← mul_div_assoc, le_div_iff₀ (mul_pos ha hb),
    ← mul_le_mul_iff_left₀ (show 0 < √(n:ℝ) by positivity)]
  calc
    _ = 0.34*Real.exp (-0.083*k) * (A * (B * √(n:ℝ))) := by
      change _ * (A*B) * √(n:ℝ) = _
      ring
    _ ≤ 0.34*Real.exp (-0.083*k) * (1.25*(1.19*1.01^k*X)) := by gcongr
    _ = (0.34*1.25*1.19)*(Real.exp (-0.083*k)*1.01^k)*X := by ring
    _ ≤ (0.49*1.14*0.92)*Real.exp (-0.073*H n k)*X := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) h9 (by positivity) (by norm_num)) hx.le
    _ = (0.49 * Real.exp (-0.073*H n k) * X) * (1.14*0.92) := by ring
    _ ≤ (reference n k * √(k:ℝ)) * (1.14*C) := by gcongr
    _ = (reference n k * (1.14*√(k:ℝ))) * C := by ring
    _ ≤ (reference n k * (√R*√(n:ℝ))) * C := by gcongr
    _ = _ := by ring

theorem test (hn : 100 ≤ n) (hk : 0 < k) (hu : 2*k ≤ n) :
    ∃ f : ℝ → ℝ, Admissible n f ∧ 0.34*Real.exp (-0.083*k) ≤
      |iteratedDeriv k f 0| / D n k := by
  obtain ⟨f,hf,he⟩ := second_test_theorem (n := n) (k := k) (z := 0.1)
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
  rw [Spline.chebyshev_endpoint (by omega : 0 < n) (by omega : k ≤ n)] at he
  exact ⟨f,hf,(fractional_lower hn hk hu).trans he⟩

#print axioms test
end KiwiLean.R411.Half
