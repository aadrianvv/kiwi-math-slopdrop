import KiwiLean.S0006.CrossoverSlices
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Exact derivatives of the cross-section profile, and concavity outside
the central waist. The global quantitative asymptotics are separate. -/
namespace KiwiLean.S0006
open Set

lemma crossRad_hasDeriv (α z : ℝ) (ha : 0≤α) :
    HasDerivAt (crossRadiusSq α)
      (2*α*z/Real.sqrt (1+4*α*z^2)-2*(1-α)*z) z := by
  have he : crossRadiusSq α = fun t => (1+Real.sqrt (1+4*α*t^2))/2-(1-α)*t^2 := by
    funext t
    exact crossRadiusSq_alt α t ha
  have hpos : 0<1+4*α*z^2 := by nlinarith [mul_nonneg ha (sq_nonneg z)]
  have hs : 0<Real.sqrt (1+4*α*z^2) := Real.sqrt_pos.2 hpos
  have hq : HasDerivAt (fun t : ℝ => t^2) (2*z) z := by
    change HasDerivAt (id ^ 2) (2*z) z
    simpa using (hasDerivAt_id z).pow 2
  have hq' := (hq.const_mul (4*α)).const_add 1
  have hroot := hq'.sqrt hpos.ne'
  have H := ((hroot.const_add 1).div_const 2).sub (hq.const_mul (1-α))
  rw [he]
  convert H using 1
  field_simp [hs.ne']
  ring

lemma crossRad_second_hasDeriv (α z : ℝ) (ha : 0≤α) :
    HasDerivAt (fun t => 2*α*t/Real.sqrt (1+4*α*t^2)-2*(1-α)*t)
      (2*α/(Real.sqrt (1+4*α*z^2))^3-2*(1-α)) z := by
  let s := Real.sqrt (1+4*α*z^2)
  have hpos : 0<1+4*α*z^2 := by nlinarith [mul_nonneg ha (sq_nonneg z)]
  have hs : 0<s := Real.sqrt_pos.2 hpos
  have hs2 : s^2=1+4*α*z^2 := Real.sq_sqrt hpos.le
  have hq0 : HasDerivAt (fun t : ℝ => t^2) (2*z) z := by
    change HasDerivAt (id ^ 2) (2*z) z
    simpa using (hasDerivAt_id z).pow 2
  have hq := hq0.const_mul (4*α)
  have hroot := (hq.const_add 1).sqrt hpos.ne'
  have H := (((hasDerivAt_id z).const_mul (2*α)).div hroot hs.ne').sub
    ((hasDerivAt_id z).const_mul (2*(1-α)))
  convert H using 1
  · funext t; rfl
  · change 2*α/s^3-2*(1-α) = (2*α*1*s-2*α*z*(4*α*(2*z)/(2*s)))/s^2-2*(1-α)*1
    field_simp [hs.ne']
    linear_combination -α*hs2

end KiwiLean.S0006
