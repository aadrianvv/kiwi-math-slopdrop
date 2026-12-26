import KiwiLean.R007.ShellGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! No horizon-dependent factor is required when pricing each true
continuous cell excursion. At physical y≥1 the natural unscaled
decaying-wall tolerance is at least one, for η≤1/2. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Real

theorem physical_weight_floor (T η y:ℝ)(en:0≤η)(eh:η≤1/2)(hy:1≤y):
    1≤sqrt y*exp (-η*endDepth T (log y)):=by
  have yp:0<y:=zero_lt_one.trans_le hy
  rw [sqrt_eq_rpow,rpow_def_of_pos yp,←exp_add]
  conv_lhs => rw [←exp_zero]
  rw [exp_le_exp]
  have D:endDepth T (log y)≤log y:=min_le_left _ _
  have P:=mul_le_mul_of_nonneg_left D en
  have Q:=mul_nonneg (sub_nonneg.mpr eh) (log_nonneg hy)
  nlinarith only [P,Q]

theorem bad_seam_forces_excursion (T η w y B:ℝ)(k:ℕ)(kp:0<k)
    (en:0≤η)(eh:η≤1/2)(wp:0≤w)(hy:1≤y)
    (bad:sqrt y*w*exp (-η*endDepth T (log y))<(sqrt 2/(k:ℝ))*|B|):
    w*(k:ℝ)/sqrt 2 < |B|:=by
  have a:0<(k:ℝ):=by exact_mod_cast kp
  have s:0<sqrt (2:ℝ):=by positivity
  have H:=mul_le_mul_of_nonneg_right (physical_weight_floor T η y en eh hy) wp
  have W:w<(sqrt 2/(k:ℝ))*|B|:=by linarith only [H,bad]
  apply (div_lt_iff₀ s).mpr
  have L:=mul_lt_mul_of_pos_right W a
  rw [show ((sqrt 2/(k:ℝ))*|B|)*(k:ℝ)=|B| * sqrt 2 by field_simp [a.ne']] at L
  linarith

#print axioms physical_weight_floor
#print axioms bad_seam_forces_excursion
end KiwiLean.R007.Gaussian
