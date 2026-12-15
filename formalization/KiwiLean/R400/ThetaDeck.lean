module

public import KiwiLean.R400.ThetaLambdaTransforms

@[expose] public section

/-!
# R400 §2: the actual fractional deck maps

The generators are A=T² and B=S A S, with the same orientation as
the manuscript. Invariance of the theta ratio under the four explicit
fractional maps is obtained from the already checked S and T formulas.
No claim that these maps comprise the full deck group is made here.
-/

namespace KiwiLean.R400.ThetaDeck

open JacobiProduct ThetaLambdaLaw ThetaLambdaTransforms
noncomputable section

def A (z : ℂ) : ℂ := T (T z)
def Ainv (z : ℂ) : ℂ := z - 2
def B (z : ℂ) : ℂ := S (A (S z))
def Binv (z : ℂ) : ℂ := S (Ainv (S z))

/-- Positive trace-ten word, acting rightmost matrix first. -/
def W (z : ℂ) : ℂ := A (A (A (B z)))
def Winv (z : ℂ) : ℂ := Binv (Ainv (Ainv (Ainv z)))

theorem A_upper {z : ℂ} (hz : z ∈ upper) : A z ∈ upper := T_upper (T_upper hz)

theorem Ainv_upper {z : ℂ} (hz : z ∈ upper) : Ainv z ∈ upper := by
  change 0 < z.im at hz
  change 0 < (z - 2).im
  simpa using hz

theorem B_upper {z : ℂ} (hz : z ∈ upper) : B z ∈ upper := S_upper (A_upper (S_upper hz))

theorem Binv_upper {z : ℂ} (hz : z ∈ upper) : Binv z ∈ upper :=
  S_upper (Ainv_upper (S_upper hz))

theorem W_upper {z : ℂ} (hz : z ∈ upper) : W z ∈ upper :=
  A_upper (A_upper (A_upper (B_upper hz)))

theorem Winv_upper {z : ℂ} (hz : z ∈ upper) : Winv z ∈ upper :=
  Binv_upper (Ainv_upper (Ainv_upper (Ainv_upper hz)))

theorem A_apply (z : ℂ) : A z = z + 2 := by unfold A T; ring

theorem A_Ainv (z : ℂ) : A (Ainv z) = z := by rw [A_apply, Ainv, sub_add_cancel]

theorem Ainv_A (z : ℂ) : Ainv (A z) = z := by rw [Ainv, A_apply, add_sub_cancel_right]

theorem S_S (z : ℂ) : S (S z) = z := by
  simp [S, neg_div]

theorem Binv_B (z : ℂ) : Binv (B z) = z := by
  simp only [Binv, B, S_S, Ainv_A]

theorem B_Binv (z : ℂ) : B (Binv z) = z := by
  simp only [Binv, B, S_S, A_Ainv]

theorem Winv_W (z : ℂ) : Winv (W z) = z := by
  simp only [Winv, W, Ainv_A, Binv_B]

theorem W_Winv (z : ℂ) : W (Winv z) = z := by
  simp only [Winv, W, B_Binv, A_Ainv]

theorem lambda_A {z : ℂ} (hz : z ∈ upper) :
    thetaLambda (A z) = thetaLambda z := thetaLambda_T_squared hz

theorem lambda_Ainv {z : ℂ} (hz : z ∈ upper) :
    thetaLambda (Ainv z) = thetaLambda z := by
  have h := lambda_A (Ainv_upper hz)
  rwa [A_Ainv, eq_comm] at h

theorem lambda_B {z : ℂ} (hz : z ∈ upper) :
    thetaLambda (B z) = thetaLambda z := by
  unfold B
  rw [thetaLambda_S (A_upper (S_upper hz)), lambda_A (S_upper hz), thetaLambda_S hz]
  ring

theorem lambda_Binv {z : ℂ} (hz : z ∈ upper) :
    thetaLambda (Binv z) = thetaLambda z := by
  have h := lambda_B (Binv_upper hz)
  rwa [B_Binv, eq_comm] at h

theorem lambda_W {z : ℂ} (hz : z ∈ upper) :
    thetaLambda (W z) = thetaLambda z := by
  unfold W
  rw [lambda_A (A_upper (A_upper (B_upper hz))), lambda_A (A_upper (B_upper hz)),
    lambda_A (B_upper hz), lambda_B hz]

theorem lambda_Winv {z : ℂ} (hz : z ∈ upper) :
    thetaLambda (Winv z) = thetaLambda z := by
  have h := lambda_W (Winv_upper hz)
  rwa [W_Winv, eq_comm] at h

private theorem twoSub_ne_zero {z : ℂ} (hz : z ∈ upper) : 2 * z - 1 ≠ 0 := by
  have im : 0 < z.im := hz
  intro e
  have imaginary := congrArg Complex.im e
  simp [Complex.sub_im, Complex.mul_im] at imaginary
  linarith

/-- Record the sign convention of the source, so the later chart
calculation is for exactly the A and B used there. -/
theorem B_apply {z : ℂ} (hz : z ∈ upper) : B z = z / (1 - 2 * z) := by
  have nz := tau_ne_zero hz
  unfold B
  rw [A_apply]
  have entry : S z + 2 = (2 * z - 1) / z := by
    unfold S
    rw [sub_div, mul_div_cancel_right₀ _ nz]
    ring
  rw [entry]
  unfold S
  have denom : 1 - 2 * z = -(2 * z - 1) := by ring
  rw [div_div_eq_mul_div, neg_mul, one_mul, denom, div_neg, neg_div]

theorem W_apply {z : ℂ} (hz : z ∈ upper) :
    W z = (11 * z - 6) / (2 * z - 1) := by
  unfold W
  simp only [A_apply, B_apply hz]
  have nz : 2 * z - 1 ≠ 0 := twoSub_ne_zero hz
  have denom : 1 - 2 * z = -(2 * z - 1) := by ring
  rw [denom, div_neg]
  calc
    _ = 6 - z / (2 * z - 1) := by ring
    _ = _ := by
      apply (eq_div_iff nz).mpr
      rw [sub_mul, div_mul_cancel₀ _ nz]
      ring

end
end KiwiLean.R400.ThetaDeck
