module

public import KiwiLean.R400.FixedMajorantOddSeries
public import KiwiLean.R400.FixedMajorantLogPulse
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# The actual radius-23 function W and its (7) analytic estimates

This is the original holomorphic majorant formula, expressed as the
rotated odd inverse-square series together with the logarithmic
corrections of the three marks (and possibly one critical point).
The derivative estimates use geometric domination of that very
series. The boundary comparison with L belongs to a separate step.
-/

namespace KiwiLean.R400.FixedMajorantFunction

open Set Filter Metric Complex
open scoped Topology ComplexConjugate
open FixedMajorantOddSeries FixedMajorantLogPulse
noncomputable section

def angleScale (direction : ℂ) : ℂ := conj direction / 23

def anglePoint (direction z : ℂ) : ℂ := angleScale direction * z

def angularW (direction z : ℂ) : ℂ :=
  (Real.pi:ℂ) - (8/(Real.pi:ℂ))*oddSeries (anglePoint direction z)

def angularFirst (direction z : ℂ) : ℂ :=
  -(8/(Real.pi:ℂ)) * (oddFirst (anglePoint direction z) * angleScale direction)

def angularSecond (direction z : ℂ) : ℂ :=
  -(8/(Real.pi:ℂ)) * ((oddSecond (anglePoint direction z) * angleScale direction) * angleScale direction)

theorem norm_angleScale {direction : ℂ} (unit : ‖direction‖ = 1) :
    ‖angleScale direction‖ = 1/23 := by
  rw [angleScale, norm_div, Complex.norm_conj, unit]
  norm_num

theorem norm_anglePoint {direction : ℂ} (unit : ‖direction‖ = 1) (z : ℂ) :
    ‖anglePoint direction z‖ = ‖z‖/23 := by
  rw [anglePoint, norm_mul, norm_angleScale unit]
  ring

private theorem anglePoint_hasDerivAt (direction z : ℂ) :
    HasDerivAt (anglePoint direction) (angleScale direction) z := by
  change HasDerivAt (fun y : ℂ => angleScale direction * y) (angleScale direction) z
  simpa only [id_eq, mul_one] using (hasDerivAt_id z).const_mul (angleScale direction)

private theorem angularW_hasDerivAt {direction z : ℂ} (unit : ‖direction‖ = 1)
    (inDisk : ‖z‖ < 23) : HasDerivAt (angularW direction) (angularFirst direction z) z := by
  have inside : ‖anglePoint direction z‖ < 1 := by
    rw [norm_anglePoint unit]
    linarith
  have core := (oddSeries_hasDerivAt inside).comp z (anglePoint_hasDerivAt direction z)
  change HasDerivAt (fun y : ℂ => (Real.pi:ℂ) - (8/(Real.pi:ℂ)) *
    oddSeries (anglePoint direction y)) (angularFirst direction z) z
  simpa only [angularFirst, Function.comp_apply, neg_mul] using
    ((core.const_mul (8/(Real.pi:ℂ))).const_sub (Real.pi:ℂ))

private theorem angularFirst_hasDerivAt {direction z : ℂ} (unit : ‖direction‖ = 1)
    (inDisk : ‖z‖ < 23) : HasDerivAt (angularFirst direction) (angularSecond direction z) z := by
  have inside : ‖anglePoint direction z‖ < 1 := by
    rw [norm_anglePoint unit]
    linarith
  exact (((oddFirst_hasDerivAt inside).comp z (anglePoint_hasDerivAt direction z)).mul_const
    (angleScale direction)).const_mul _

theorem angularW_continuous {direction : ℂ} (unit : ‖direction‖=1) :
    ContinuousOn (angularW direction) (closedBall (0:ℂ) 23) := by
  have continuousAngle : Continuous (anglePoint direction) := by unfold anglePoint; fun_prop
  have into : MapsTo (anglePoint direction) (closedBall (0:ℂ) 23) (closedBall (0:ℂ) 1) := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz ⊢
    rw [norm_anglePoint unit]
    linarith
  unfold angularW
  exact continuousOn_const.sub
    (continuousOn_const.mul (oddSeries_continuous_closedDisk.comp continuousAngle.continuousOn into))

theorem angularW_zero (direction : ℂ) : angularW direction 0 = (Real.pi:ℂ) := by
  simp [angularW, anglePoint, oddSeries_zero]

private theorem angularFirst_norm_le {direction z : ℂ} (unit : ‖direction‖=1)
    (inside : ‖z‖ ≤ 1) :
    ‖angularFirst direction z‖ ≤ (8/Real.pi)*(1-(1/23:ℝ)^2)⁻¹*(1/23) := by
  have small : ‖anglePoint direction z‖ ≤ 1/23 := by rw [norm_anglePoint unit]; gcongr
  have term := oddFirst_norm_le small (by norm_num : (1:ℝ)/23 < 1)
  rw [angularFirst, norm_mul, norm_mul, norm_neg, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_angleScale unit]
  rw [show ‖(8:ℂ)‖ = 8 by norm_num]
  calc
    _ ≤ (8/Real.pi)*((1-(1/23:ℝ)^2)⁻¹ * (1/23)) := by gcongr
    _ = _ := by ring

private theorem angularSecond_half_norm_le {direction z : ℂ} (unit : ‖direction‖=1)
    (inside : ‖z‖ ≤ 1) :
    ‖angularSecond direction z‖/2 ≤
      ((8/Real.pi)*((1/23)*(1-(1/23:ℝ)^2)⁻¹)*(1/23)*(1/23))/2 := by
  have small : ‖anglePoint direction z‖ ≤ 1/23 := by rw [norm_anglePoint unit]; gcongr
  have term := oddSecond_norm_le small (by norm_num : (1:ℝ)/23 < 1)
  rw [angularSecond, norm_mul, norm_mul, norm_mul, norm_neg, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_angleScale unit]
  rw [show ‖(8:ℂ)‖ = 8 by norm_num]
  calc
    _ ≤ ((8/Real.pi)*(((1/23)*(1-(1/23:ℝ)^2)⁻¹)*(1/23)*(1/23)))/2 := by gcongr
    _ = _ := by ring

def caseConstant (critical : Bool) : ℝ := if critical then 253 else 5819

def optionalPulse (critical : Bool) (x z : ℂ) : ℂ := if critical then logPulse x z else 0

def optionalFirst (critical : Bool) (x z : ℂ) : ℂ := if critical then logFirst x z else 0

def optionalSecond (critical : Bool) (x z : ℂ) : ℂ := if critical then logSecond x z else 0

def majorantW (critical : Bool) (direction a b c x z : ℂ) : ℂ :=
  (Real.log (caseConstant critical):ℂ) + angularW direction z +
    logPulse a z + logPulse b z + logPulse c z - optionalPulse critical x z

def majorantFirst (critical : Bool) (direction a b c x z : ℂ) : ℂ :=
  angularFirst direction z + logFirst a z + logFirst b z + logFirst c z -
    optionalFirst critical x z

def majorantSecond (critical : Bool) (direction a b c x z : ℂ) : ℂ :=
  angularSecond direction z + logSecond a z + logSecond b z + logSecond c z -
    optionalSecond critical x z

/-- Only the actual marked moduli and unit direction are relevant
to the quantitative estimates in (7). -/
structure MajorantMarks (direction a b c x : ℂ) : Prop where
  directionUnit : ‖direction‖ = 1
  aBound : ‖a‖ ≤ 1
  bBound : ‖b‖ ≤ 1
  cBound : ‖c‖ ≤ 1
  xBound : ‖x‖ ≤ 2

private theorem optionalPulse_hasDerivAt (critical : Bool) {x z : ℂ}
    (xBound : ‖x‖ ≤ 2) (zBound : ‖z‖ ≤ 23) :
    HasDerivAt (optionalPulse critical x) (optionalFirst critical x z) z := by
  cases critical
  · exact hasDerivAt_const z 0
  · exact logPulse_hasDerivAt xBound zBound

private theorem optionalFirst_hasDerivAt (critical : Bool) {x z : ℂ}
    (xBound : ‖x‖ ≤ 2) (zBound : ‖z‖ ≤ 23) :
    HasDerivAt (optionalFirst critical x) (optionalSecond critical x z) z := by
  cases critical
  · exact hasDerivAt_const z 0
  · exact logFirst_hasDerivAt xBound zBound

theorem majorantW_hasDerivAt (critical : Bool) {direction a b c x z : ℂ}
    (marks : MajorantMarks direction a b c x) (inside : ‖z‖ < 23) :
    HasDerivAt (majorantW critical direction a b c x)
      (majorantFirst critical direction a b c x z) z := by
  have d := angularW_hasDerivAt marks.directionUnit inside
  exact (((((d.const_add _).add (logPulse_hasDerivAt (marks.aBound.trans (by norm_num)) inside.le)).add
    (logPulse_hasDerivAt (marks.bBound.trans (by norm_num)) inside.le)).add
    (logPulse_hasDerivAt (marks.cBound.trans (by norm_num)) inside.le)).sub
    (optionalPulse_hasDerivAt critical marks.xBound inside.le))

theorem majorantFirst_hasDerivAt (critical : Bool) {direction a b c x z : ℂ}
    (marks : MajorantMarks direction a b c x) (inside : ‖z‖ < 23) :
    HasDerivAt (majorantFirst critical direction a b c x)
      (majorantSecond critical direction a b c x z) z := by
  have d := angularFirst_hasDerivAt marks.directionUnit inside
  exact ((((d.add (logFirst_hasDerivAt (marks.aBound.trans (by norm_num)) inside.le)).add
    (logFirst_hasDerivAt (marks.bBound.trans (by norm_num)) inside.le)).add
    (logFirst_hasDerivAt (marks.cBound.trans (by norm_num)) inside.le)).sub
    (optionalFirst_hasDerivAt critical marks.xBound inside.le))

theorem majorantW_diffContOnCl (critical : Bool) {direction a b c x : ℂ}
    (marks : MajorantMarks direction a b c x) :
    DiffContOnCl ℂ (majorantW critical direction a b c x) (ball (0:ℂ) 23) := by
  constructor
  · intro z hz
    exact (majorantW_hasDerivAt critical marks
      (by simpa only [mem_ball, dist_zero_right] using hz)).differentiableAt.differentiableWithinAt
  · rw [closure_ball _ (by norm_num : (23:ℝ) ≠ 0)]
    have d := angularW_continuous marks.directionUnit
    have e : ContinuousOn (optionalPulse critical x) (closedBall (0:ℂ) 23) := by
      cases critical
      · exact continuousOn_const
      · exact logPulse_continuous_closedDisk marks.xBound
    have da := logPulse_continuous_closedDisk (marks.aBound.trans (by norm_num : (1:ℝ) ≤ 2))
    have db := logPulse_continuous_closedDisk (marks.bBound.trans (by norm_num : (1:ℝ) ≤ 2))
    have dc := logPulse_continuous_closedDisk (marks.cBound.trans (by norm_num : (1:ℝ) ≤ 2))
    exact (((((continuousOn_const.add d).add da).add db).add dc).sub e)

private theorem log253_upper : Real.log 253 + Real.pi < 868/100 := by
  have decomp : Real.log 253 =
      8*Real.log 2 + Real.log (253/256) := by
    conv_lhs => rw [show (253:ℝ) = 2^8*(253/256) by norm_num]
    rw [Real.log_mul (by norm_num : (2:ℝ)^8 ≠ 0) (by norm_num), Real.log_pow]
    norm_num
  rw [decomp]
  have tight := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<253/256)
  have two := Real.log_two_lt_d9
  have pi := Real.pi_lt_d4
  linarith

private theorem log5819_upper : Real.log 5819 + Real.pi < 1182/100 := by
  let a := 4096*Real.sqrt 2
  have ap : 0 < a := by dsimp [a]; positivity
  have decomp : Real.log 5819 =
      (25/2)*Real.log 2 + Real.log (5819/a) := by
    conv_lhs => rw [show (5819:ℝ)=a*(5819/a) by field_simp [ap.ne']]
    rw [Real.log_mul ap.ne' (by positivity)]
    unfold a
    rw [show (4096:ℝ)=2^12 by norm_num,
      Real.log_mul (by norm_num : (2:ℝ)^12≠0) (Real.sqrt_ne_zero'.2 (by norm_num)),
      Real.log_pow, Real.log_sqrt (by norm_num)]
    norm_num
    ring
  have small : (141:ℝ)/100 ≤ Real.sqrt 2 :=
    (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have den : (4096:ℝ)*(141/100) ≤ a := mul_le_mul_of_nonneg_left small (by norm_num)
  have ratio : 5819/a ≤ 5819/(4096*(141/100)) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) den
  have low := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<5819/a)
  rw [decomp]
  linarith [Real.log_two_lt_d9,Real.pi_lt_d4]

theorem majorantW_zero_re (critical : Bool) (direction a b c x : ℂ) :
    (majorantW critical direction a b c x 0).re <
      (if critical then 868/100 else 1182/100) := by
  cases critical
  · simpa only [majorantW, caseConstant, Bool.false_eq_true, ite_false, angularW_zero,
      logPulse_zero, optionalPulse, Complex.add_re, Complex.ofReal_re, add_zero, sub_zero,
      Complex.zero_re] using log5819_upper
  · simpa only [majorantW, caseConstant, ite_true, angularW_zero,
      logPulse_zero, optionalPulse, Complex.add_re, Complex.ofReal_re, add_zero, sub_zero,
      Complex.zero_re] using log253_upper

private theorem optionalFirst_scalar_bound (critical : Bool) {x z : ℂ}
    (xb : ‖x‖ ≤ 2) (zb : ‖z‖ ≤ 1) : ‖optionalFirst critical x z‖ ≤ 2/(529-2) := by
  cases critical
  · norm_num [optionalFirst]
  · exact logFirst_norm_le xb le_rfl zb

private theorem optionalSecond_scalar_bound (critical : Bool) {x z : ℂ}
    (xb : ‖x‖ ≤ 2) (zb : ‖z‖ ≤ 1) :
    ‖optionalSecond critical x z‖/2 ≤ 2^2/(2*(529-2)^2) := by
  cases critical
  · norm_num [optionalSecond]
  · exact logSecond_half_norm_le xb le_rfl zb

private theorem norm_four_sub_le (w a b c x : ℂ) :
    ‖w+a+b+c-x‖ ≤ ‖w‖+‖a‖+‖b‖+‖c‖+‖x‖ :=
by
  calc
    _ ≤ ‖w+a+b+c‖+‖x‖ := norm_sub_le _ _
    _ ≤ (‖w+a+b‖+‖c‖)+‖x‖ :=
      add_le_add (norm_add_le (w+a+b) c) le_rfl
    _ ≤ ((‖w+a‖+‖b‖)+‖c‖)+‖x‖ :=
      add_le_add (add_le_add (norm_add_le (w+a) b) le_rfl) le_rfl
    _ ≤ _ := add_le_add (add_le_add (add_le_add (norm_add_le w a) le_rfl) le_rfl) le_rfl

theorem majorantW_first_bound (critical : Bool) {direction a b c x z : ℂ}
    (marks : MajorantMarks direction a b c x) (inside : ‖z‖ ≤ 1) :
    ‖deriv (majorantW critical direction a b c x) z‖ < 121/1000 := by
  have v : ‖z‖ < 23 := by linarith
  rw [(majorantW_hasDerivAt critical marks v).deriv, majorantFirst]
  apply (norm_four_sub_le _ _ _ _ _).trans_lt
  have first := angularFirst_norm_le marks.directionUnit inside
  have p := logFirst_norm_le marks.aBound (by norm_num) inside
  have q := logFirst_norm_le marks.bBound (by norm_num) inside
  have r := logFirst_norm_le marks.cBound (by norm_num) inside
  have extra := optionalFirst_scalar_bound critical marks.xBound inside
  have pi : 8/Real.pi ≤ 8/(314/100) := by
    gcongr
    linarith [Real.pi_gt_d2]
  have margin : (8/Real.pi)*(1-(1/23:ℝ)^2)⁻¹*(1/23) ≤
      (8/(314/100))*(1-(1/23:ℝ)^2)⁻¹*(1/23) := by gcongr
  norm_num at margin first p q r extra ⊢
  linarith

theorem majorantW_second_bound (critical : Bool) {direction a b c x z : ℂ}
    (marks : MajorantMarks direction a b c x) (inside : ‖z‖ ≤ 1) :
    ‖deriv (deriv (majorantW critical direction a b c x)) z‖/2 < 5/1000 := by
  have v : ‖z‖ < 23 := by linarith
  have eq : deriv (majorantW critical direction a b c x) =ᶠ[nhds z]
      majorantFirst critical direction a b c x := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds v] with y hy
    exact (majorantW_hasDerivAt critical marks hy).deriv
  rw [eq.deriv_eq, (majorantFirst_hasDerivAt critical marks v).deriv, majorantSecond]
  have sum := norm_four_sub_le
    (angularSecond direction z) (logSecond a z) (logSecond b z) (logSecond c z) (optionalSecond critical x z)
  have angle := angularSecond_half_norm_le marks.directionUnit inside
  have p := logSecond_half_norm_le marks.aBound (by norm_num) inside
  have q := logSecond_half_norm_le marks.bBound (by norm_num) inside
  have r := logSecond_half_norm_le marks.cBound (by norm_num) inside
  have extra := optionalSecond_scalar_bound critical marks.xBound inside
  have pi : 8/Real.pi ≤ 8/3 := by gcongr; exact Real.pi_gt_three.le
  have margin : ((8/Real.pi)*((1/23)*(1-(1/23:ℝ)^2)⁻¹)*(1/23)*(1/23))/2 ≤
      ((8/3)*((1/23)*(1-(1/23:ℝ)^2)⁻¹)*(1/23)*(1/23))/2 := by gcongr
  norm_num at margin angle p q r extra ⊢
  linarith

end
end KiwiLean.R400.FixedMajorantFunction
