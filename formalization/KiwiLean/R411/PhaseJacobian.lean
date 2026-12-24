import KiwiLean.R411.OscillationBranch

/-! # The two inverse Jacobians at a common height

The tangent line at x bounds the square root of the phase rise by
√x |√v − √T/x|. In the case of two preimages the secant lower bound
p x y ≤ T lets the two inverse Jacobians share a single budget. -/
namespace KiwiLean.R411.Oscillation
open Real

theorem tangent_sqrt {s x u T v : ℝ} (hx : 0 < x) (hu : 0 < u)
    (ht : 0 ≤ T) (hv : 0 ≤ v) (rise : s ≤ v*(x-u)+T/x-T/u) :
    √s ≤ √x * |√v - √T/x| := by
  have am : 2*√v*√T ≤ u*v+T/u := by
    rw [← sub_le_iff_le_add',le_div_iff₀ hu]
    nlinarith only [sq_nonneg (u*√v - √T), congrArg (fun z : ℝ => u^2*z)
      (sq_sqrt hv),sq_sqrt ht]
  apply (sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,sq_sqrt hx.le,sq_abs]
  have e : x * (√v - √T/x)^2 = x*v + T/x - 2*√v*√T := by
    field_simp
    ring_nf
    rw [sq_sqrt ht, sq_sqrt hv]
  linarith only [e,rise,am]

theorem jac_estimate {s x T v p : ℝ} (hx : 0 < x) (ht : 0 ≤ T) (hp : 0 < p)
    (hv : p ≤ v) (nz : v-T/x^2 ≠ 0) (rise : √s ≤ √x * |√v - √T/x|) :
    (√x * |v-T/x^2|)⁻¹ * √s ≤ (√p + √T/x)⁻¹ := by
  have h1 : 0 < √p + √T/x := by positivity
  have h2 : 0 < √x * |v-T/x^2| := mul_pos (sqrt_pos.mpr hx) (abs_pos.mpr nz)
  rw [inv_mul_le_iff₀ h2,← div_eq_mul_inv, le_div_iff₀ h1]
  refine (mul_le_mul rise (add_le_add_left (sqrt_le_sqrt hv) _) h1.le (by positivity)).trans_eq ?_
  rw [mul_assoc, ← abs_of_nonneg (show 0 ≤ √v + √T/x by positivity),← abs_mul,
    mul_comm (√v - √T / x),← sq_sub_sq, sq_sqrt (hp.le.trans hv),div_pow,sq_sqrt ht]

theorem jac_pair {x y T p : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : 0 ≤ T) (hp : 0 < p) (secant : p*x*y ≤ T) :
    (√p + √T/x)⁻¹ + (√p + √T/y)⁻¹ ≤ (√p)⁻¹ := by
  have h : 0 < √p := sqrt_pos.mpr hp
  have h' : 0 ≤ √T := sqrt_nonneg _
  field_simp
  nlinarith only [secant,sq_sqrt ht, congrArg (fun z : ℝ => z*x*y) (sq_sqrt hp.le)]

#print axioms tangent_sqrt
#print axioms jac_estimate
#print axioms jac_pair
end KiwiLean.R411.Oscillation
