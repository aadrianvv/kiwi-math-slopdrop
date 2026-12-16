module

public import KiwiLean.R400.FixedMajorantFunction
public import KiwiLean.R400.FixedMajorantTriangleBoundary
public import KiwiLean.R400.FixedHarmonicMaximum
public import KiwiLean.R400.FixedLogDerivativeEstimates
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

@[expose] public section

/-!
# The original boundary estimate implies the actual majorant (7)

FIXED-COUNTS.md §3, equations (5) and (7), and source lines 105–125.
The input is exactly the radius-23 inequality furnished by the
Hempel–Jenkins and winding argument, not a supplied majorant W.
Every boundary term, numerical bound and maximum comparison is proved
for the explicit analytic function. This does not prove Hempel–Jenkins
or the extremal factorization (5).
-/

namespace KiwiLean.R400.FixedMajorantFromBoundary

open Set Metric Complex InnerProductSpace
open scoped ComplexConjugate
open FixedMajorantFunction FixedMajorantLogPulse FixedMajorantTriangleBoundary
open FixedHarmonicMaximum FixedLogDerivativeEstimates
noncomputable section

def markProduct (a b c z : ℂ) : ℂ := (z-a)*(z-b)*(z-c)

def criticalFactor (critical : Bool) (x z : ℂ) : ℂ :=
  if critical then z-x else 1

def logarithmicBoundaryFactor (critical : Bool) (L : ℂ → ℂ) (a b c x z : ℂ) : ℂ :=
  criticalFactor critical x z * Complex.exp (L z) / markProduct a b c z

/-- Equation (5) is needed only at the comparison circle. The domain
assumption on L includes continuity at this circle as in R > 39. -/
structure BoundaryInputs (critical : Bool) (M L : ℂ → ℂ) (direction a b c x : ℂ) : Prop where
  marks : MajorantMarks direction a b c x
  holomorphicL : DiffContOnCl ℂ L (ball (0:ℂ) 23)
  factorization5 : ∀ z : ℂ, ‖z‖ = 23 →
    M z = logarithmicBoundaryFactor critical L a b c x z
  boundary107 : ∀ z : ℂ, ‖z‖ = 23 →
    Real.log (23*‖M z‖) ≤ Real.log 11 + 2*|(anglePoint direction z).arg|

private theorem pole_ne_on_circle {u z : ℂ} (small : ‖u‖ ≤ 2) (circle : ‖z‖=23) :
    z-u ≠ 0 := by
  intro h
  rw [← sub_eq_zero.mp h, circle] at small
  norm_num at small

private theorem log_mark_distance {u z : ℂ} (small : ‖u‖ ≤ 2) (circle : ‖z‖=23) :
    Real.log ‖z-u‖ = Real.log 23+(logPulse u z).re := by
  have znz : z ≠ 0 := norm_pos_iff.mp (by rw [circle]; norm_num)
  have factor : z*(1-u/z) = z-u := by field_simp
  have nz : 1-u/z ≠ 0 := by
    intro e
    rw [e, mul_zero] at factor
    exact pole_ne_on_circle small circle factor.symm
  rw [← factor, norm_mul, circle, Real.log_mul (by norm_num) (norm_ne_zero_iff.mpr nz),
    logPulse_re_on_circle _ circle]

private theorem log_mark_product {a b c z : ℂ} (aBound : ‖a‖ ≤ 1) (bBound : ‖b‖ ≤ 1)
    (cBound : ‖c‖ ≤ 1) (circle : ‖z‖=23) :
    Real.log ‖markProduct a b c z‖ = 3*Real.log 23 +
      (logPulse a z).re + (logPulse b z).re + (logPulse c z).re := by
  have aSmall := aBound.trans (by norm_num : (1:ℝ) ≤ 2)
  have bSmall := bBound.trans (by norm_num : (1:ℝ) ≤ 2)
  have cSmall := cBound.trans (by norm_num : (1:ℝ) ≤ 2)
  have ap := norm_ne_zero_iff.mpr (pole_ne_on_circle aSmall circle)
  have bp := norm_ne_zero_iff.mpr (pole_ne_on_circle bSmall circle)
  have cp := norm_ne_zero_iff.mpr (pole_ne_on_circle cSmall circle)
  rw [markProduct, norm_mul, norm_mul, Real.log_mul (mul_ne_zero ap bp) cp, Real.log_mul ap bp,
    log_mark_distance aSmall circle, log_mark_distance bSmall circle, log_mark_distance cSmall circle]
  ring

private theorem log_critical_factor (critical : Bool) {x z : ℂ}
    (small : ‖x‖ ≤ 2) (circle : ‖z‖=23) :
    Real.log ‖criticalFactor critical x z‖ =
      (if critical then Real.log 23 else 0) + (optionalPulse critical x z).re := by
  cases critical
  · simp [criticalFactor, optionalPulse]
  · simpa [criticalFactor, optionalPulse] using log_mark_distance small circle

private theorem log_case_constant (critical : Bool) :
    Real.log (caseConstant critical) =
      Real.log 11 + 2*Real.log 23 - (if critical then Real.log 23 else 0) := by
  cases critical
  · simp only [caseConstant, Bool.false_eq_true, ite_false]
    rw [show (5819:ℝ)=11*23^2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num : (23:ℝ)^2 ≠ 0), Real.log_pow]
    norm_num
  · simp only [caseConstant, ite_true]
    rw [show (253:ℝ)=11*23 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring

/-- Exact separation of the branch-independent logarithmic modulus in
the factorization from the radius and geometric mark terms. -/
theorem log_factorization_on_circle (critical : Bool) {L : ℂ → ℂ}
    {direction a b c x z : ℂ} (marks : MajorantMarks direction a b c x) (circle : ‖z‖=23) :
    Real.log (23*‖logarithmicBoundaryFactor critical L a b c x z‖) =
      (L z).re - 2*Real.log 23 + (if critical then Real.log 23 else 0) +
      (optionalPulse critical x z).re -
      (logPulse a z).re - (logPulse b z).re - (logPulse c z).re := by
  have ap := pole_ne_on_circle (marks.aBound.trans (by norm_num : (1:ℝ) ≤ 2)) circle
  have bp := pole_ne_on_circle (marks.bBound.trans (by norm_num : (1:ℝ) ≤ 2)) circle
  have cp := pole_ne_on_circle (marks.cBound.trans (by norm_num : (1:ℝ) ≤ 2)) circle
  have pnz : markProduct a b c z ≠ 0 := mul_ne_zero (mul_ne_zero ap bp) cp
  have cnz : criticalFactor critical x z ≠ 0 := by
    cases critical
    · exact one_ne_zero
    · exact pole_ne_on_circle marks.xBound circle
  have enz := Complex.exp_ne_zero (L z)
  have mnz : logarithmicBoundaryFactor critical L a b c x z ≠ 0 :=
    div_ne_zero (mul_ne_zero cnz enz) pnz
  rw [Real.log_mul (by norm_num) (norm_ne_zero_iff.mpr mnz), logarithmicBoundaryFactor,
    norm_div, norm_mul,
    Real.log_div (mul_ne_zero (norm_ne_zero_iff.mpr cnz) (norm_ne_zero_iff.mpr enz))
      (norm_ne_zero_iff.mpr pnz),
    Real.log_mul (norm_ne_zero_iff.mpr cnz) (norm_ne_zero_iff.mpr enz),
    Complex.norm_exp, Real.log_exp, log_mark_product marks.aBound marks.bBound marks.cBound circle,
    log_critical_factor critical marks.xBound circle]
  ring

/-- The boundary trace of W is exactly the one prescribed in the source. -/
theorem majorantW_re_on_circle (critical : Bool) {direction a b c x z : ℂ}
    (unit : ‖direction‖=1) (circle : ‖z‖=23) :
    (majorantW critical direction a b c x z).re =
      Real.log (caseConstant critical) + 2*|(anglePoint direction z).arg| +
      Real.log ‖1-a/z‖ + Real.log ‖1-b/z‖ + Real.log ‖1-c/z‖ -
      (if critical then Real.log ‖1-x/z‖ else 0) := by
  have qUnit : ‖anglePoint direction z‖=1 := by
    rw [norm_anglePoint unit, circle]
    norm_num
  have angle : (angularW direction z).re = 2*|(anglePoint direction z).arg| := by
    simpa only [angularW, Complex.sub_re, Complex.ofReal_re,
      ← Complex.ofReal_div, ← Complex.ofReal_ofNat, Complex.mul_re,
      Complex.ofReal_im, zero_mul, sub_zero] using oddSeries_triangle_boundary qUnit
  rw [majorantW, Complex.sub_re, Complex.add_re, Complex.add_re, Complex.add_re, Complex.add_re,
    Complex.ofReal_re, angle, logPulse_re_on_circle _ circle, logPulse_re_on_circle _ circle,
    logPulse_re_on_circle _ circle]
  cases critical
  · simp [optionalPulse]
  · simp [optionalPulse, logPulse_re_on_circle _ circle]

theorem L_re_le_W_re_on_circle {critical : Bool} {M L : ℂ → ℂ} {direction a b c x z : ℂ}
    (data : BoundaryInputs critical M L direction a b c x) (circle : ‖z‖=23) :
    (L z).re ≤ (majorantW critical direction a b c x z).re := by
  have h := data.boundary107 z circle
  rw [data.factorization5 z circle, log_factorization_on_circle critical data.marks circle] at h
  have w := majorantW_re_on_circle critical data.marks.directionUnit
    (a:=a) (b:=b) (c:=c) (x:=x) circle
  rw [log_case_constant critical] at w
  have opt : (optionalPulse critical x z).re =
      (if critical then Real.log ‖1-x/z‖ else 0) := by
    cases critical
    · simp [optionalPulse]
    · simp [optionalPulse, logPulse_re_on_circle _ circle]
  rw [opt, logPulse_re_on_circle _ circle, logPulse_re_on_circle _ circle,
    logPulse_re_on_circle _ circle] at h
  linarith

/-- The comparison on the whole disk, rather than just on its boundary. -/
theorem L_re_le_W_re {critical : Bool} {M L : ℂ → ℂ} {direction a b c x z : ℂ}
    (data : BoundaryInputs critical M L direction a b c x) (inside : ‖z‖<23) :
    (L z).re ≤ (majorantW critical direction a b c x z).re := by
  let W := majorantW critical direction a b c x
  have w := majorantW_diffContOnCl critical data.marks
  have d : DiffContOnCl ℂ (L-W) (ball (0:ℂ) 23) :=
    ⟨data.holomorphicL.differentiableOn.sub w.differentiableOn,
      data.holomorphicL.continuousOn.sub w.continuousOn⟩
  have h : HarmonicOnNhd (fun s : ℂ => ((L-W) s).re) (ball (0:ℂ) 23) := by
    intro s hs
    exact (d.differentiableOn.analyticOnNhd isOpen_ball s hs).harmonicAt_re
  have bound : ∀ s ∈ frontier (ball (0:ℂ) 23), ((L-W) s).re ≤ 0 := by
    intro s hs
    rw [frontier_ball _ (by norm_num : (23:ℝ) ≠ 0), mem_sphere, dist_zero_right] at hs
    exact sub_nonpos.mpr (L_re_le_W_re_on_circle data hs)
  have hz : z ∈ ball (0:ℂ) 23 := by simpa only [mem_ball, dist_zero_right] using inside
  exact sub_nonpos.mp (harmonic_le_of_frontier_le isOpen_ball Metric.isBounded_ball h
    (Complex.continuous_re.comp_continuousOn d.continuousOn) bound hz)

/-- The verified W discharges the existing §3 estimate interface on the
literal boundary input, with both cases' exact numerical constants. -/
theorem majorant7_of_boundary107 {critical : Bool} {M L : ℂ → ℂ} {direction a b c x : ℂ}
    (data : BoundaryInputs critical M L direction a b c x) :
    MajorantAt23 (majorantW critical direction a b c x) L
      (if critical then 868/100 else 1182/100) := by
  let W := majorantW critical direction a b c x
  have w := majorantW_diffContOnCl critical data.marks
  refine ⟨⟨by norm_num, ⟨w.differentiableOn.sub data.holomorphicL.differentiableOn,
    w.continuousOn.sub data.holomorphicL.continuousOn⟩, ?_⟩,
    w.differentiableOn, data.holomorphicL.differentiableOn,
    (majorantW_zero_re critical direction a b c x).le,
    fun _ hz => (majorantW_first_bound critical data.marks hz).le,
    fun _ hz => (majorantW_second_bound critical data.marks hz).le⟩
  intro z hz
  rw [mem_sphere, dist_zero_right] at hz
  exact sub_nonneg.mpr (L_re_le_W_re_on_circle data hz)

end
end KiwiLean.R400.FixedMajorantFromBoundary
