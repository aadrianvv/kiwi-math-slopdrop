module

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section

/-!
# R400: a holomorphic strip coordinate for hyperbolic monodromy

The two real fixed points of the Möbius map give a scaled cross ratio into
the upper half-plane. In this coordinate the monodromy is a positive real
dilation. The principal logarithm, rotated and scaled, makes one turn exactly
a vertical translation and maps into the sharp target strip.
-/

set_option autoImplicit false

namespace KiwiLean.R400.BEAnnulus

open Complex
open scoped UpperHalfPlane MatrixGroups

noncomputable section

/-- The complex fractional-linear formula for a real two-by-two matrix. -/
def realMobius (a b c d : ℝ) (z : ℂ) : ℂ :=
  ((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ))

private def fixedPoint (a c e : ℝ) : ℝ := (a - e) / c

private def crossRatio (c x y : ℝ) (z : ℂ) : ℂ :=
  -(c : ℂ) * ((z - (x : ℂ)) / (z - (y : ℂ)))

private theorem sub_real_ne_zero {z : ℂ} (upper : 0 < z.im) (x : ℝ) :
    z - (x : ℂ) ≠ 0 := by
  intro eq
  apply upper.ne'
  simpa using congrArg Complex.im eq

private theorem fraction_denominator_ne_zero {c d : ℝ} (hc : c ≠ 0) {z : ℂ}
    (upper : 0 < z.im) : (c : ℂ) * z + (d : ℂ) ≠ 0 := by
  intro eq
  apply mul_ne_zero hc upper.ne'
  simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im eq

private theorem crossRatio_im (c x y : ℝ) (z : ℂ) :
    (crossRatio c x y z).im =
      ((-c) * (x - y) * z.im) / Complex.normSq (z - (y : ℂ)) := by
  calc
    _ = (-c) * (z.im * (z.re - y) / Complex.normSq (z - (y : ℂ)) -
          (z.re - x) * z.im / Complex.normSq (z - (y : ℂ))) := by
      simp [crossRatio, Complex.mul_im, Complex.div_im]
    _ = _ := by
      rw [← sub_div, ← mul_div_assoc]
      congr 1
      ring

private theorem fraction_sub_fixedPoint {a b c d e : ℝ}
    (det : a * d - b * c = 1) (hc : c ≠ 0) (root : e * (a + d - e) = 1)
    {z : ℂ} (upper : 0 < z.im) :
    realMobius a b c d z - (fixedPoint a c e : ℂ) =
      (e : ℂ) * (z - (fixedPoint a c e : ℂ)) / ((c : ℂ) * z + (d : ℂ)) := by
  let x := fixedPoint a c e
  have cx : c * x = a - e := by
    change c * ((a - e) / c) = a - e
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hc]
  have bx : b = (d - e) * x := by
    apply mul_left_cancel₀ hc
    calc
      c * b = (d - e) * (a - e) := by nlinarith
      _ = c * ((d - e) * x) := by rw [← cx]; ring
  have cxC : (c : ℂ) * (x : ℂ) = (a : ℂ) - (e : ℂ) := by exact_mod_cast cx
  have bxC : (b : ℂ) = ((d : ℂ) - (e : ℂ)) * (x : ℂ) := by exact_mod_cast bx
  have den : (c : ℂ) * z + (d : ℂ) ≠ 0 := fraction_denominator_ne_zero hc upper
  apply (eq_div_iff den).2
  change (((a : ℂ) * z + (b : ℂ)) / _ - (x : ℂ)) * _ = _
  rw [sub_mul, div_mul_cancel₀ _ den]
  linear_combination -z * cxC + bxC

private def logCoordinate (ell : ℝ) (z : ℂ) : ℂ :=
  ((Real.pi / ell : ℝ) : ℂ) * I *
    (Complex.log z - ((Real.pi / 2 : ℝ) : ℂ) * I)

private theorem logCoordinate_re_lt {ell : ℝ} (ellPos : 0 < ell) {z : ℂ} (upper : 0 < z.im) :
    |(logCoordinate ell z).re| < Real.pi ^ 2 / (2 * ell) := by
  have argPos : 0 < z.arg :=
    lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr upper.le)
      (fun he => upper.ne' (Complex.arg_eq_zero_iff.mp he.symm).2)
  have argLT : z.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr upper.ne')
  have scalePos : 0 < Real.pi / ell := div_pos Real.pi_pos ellPos
  have scale : Real.pi ^ 2 / (2 * ell) = (Real.pi / ell) * (Real.pi / 2) := by
    field_simp
  have re : (logCoordinate ell z).re = -(Real.pi / ell) * (z.arg - Real.pi / 2) := by
    simp [logCoordinate, Complex.mul_re, Complex.mul_im, Complex.sub_im, Complex.log_im]
  rw [scale, re, abs_lt]
  constructor
  · have h := mul_lt_mul_of_pos_left (sub_lt_sub_right argLT (Real.pi / 2)) scalePos
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h
    linarith
  · have h := mul_lt_mul_of_pos_left (sub_lt_sub_right argPos (Real.pi / 2)) scalePos
    rw [zero_sub, mul_neg] at h
    linarith

private theorem logCoordinate_dilation {ell : ℝ} (ellPos : 0 < ell) {z : ℂ} (nonzero : z ≠ 0) :
    logCoordinate ell ((Real.exp (2 * ell) : ℂ) * z) =
      logCoordinate ell z + (2 * (Real.pi : ℂ)) * I := by
  have gain : (Real.pi / ell) * (2 * ell) = 2 * Real.pi := by
    field_simp
  have gainC :
      ((Real.pi / ell : ℝ) : ℂ) * (2 * (ell : ℂ)) = 2 * (Real.pi : ℂ) := by
    exact_mod_cast gain
  unfold logCoordinate
  rw [Complex.log_ofReal_mul (Real.exp_pos _ ) nonzero, Real.log_exp]
  push_cast at gainC ⊢
  linear_combination I * gainC

/-- Explicit real hyperbolic cross ratio followed by the principal logarithm.
The `2π i` is obtained from the actual trace, not stipulated as an input. -/
theorem real_mobius_has_strip_coordinate {a b c d ell : ℝ}
    (det : a * d - b * c = 1) (hc : c ≠ 0) (ellPos : 0 < ell)
    (trace : 2 * Real.cosh ell = a + d) :
    ∃ coordinate : ℂ → ℂ,
      AnalyticOnNhd ℂ coordinate {z | 0 < z.im} ∧
      (∀ z : ℂ, 0 < z.im → |(coordinate z).re| < Real.pi ^ 2 / (2 * ell)) ∧
      (∀ z : ℂ, 0 < z.im → coordinate (realMobius a b c d z) =
        coordinate z + (2 * (Real.pi : ℂ)) * I) := by
  let E := Real.exp ell
  let F := Real.exp (-ell)
  let x := fixedPoint a c E
  let y := fixedPoint a c F
  have sumEF : E + F = a + d := by
    rw [Real.cosh_eq] at trace
    dsimp [E, F]
    linarith
  have prodEF : E * F = 1 := by
    dsimp [E, F]
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have rootE : E * (a + d - E) = 1 := by
    rw [← sumEF, add_sub_cancel_left, prodEF]
  have rootF : F * (a + d - F) = 1 := by
    rw [← sumEF, add_sub_cancel_right, mul_comm, prodEF]
  have slopePos : 0 < (-c) * (x - y) := by
    have ev : (-c) * (x - y) = E - F := by
      dsimp [x, y, fixedPoint]
      field_simp
      ring
    rw [ev, sub_pos]
    exact Real.exp_lt_exp.mpr (by linarith)
  have upperImage (z : ℂ) (upper : 0 < z.im) : 0 < (crossRatio c x y z).im := by
    rw [crossRatio_im]
    exact div_pos (mul_pos slopePos upper) (Complex.normSq_pos.mpr (sub_real_ne_zero upper y))
  have dilation (z : ℂ) (upper : 0 < z.im) :
      crossRatio c x y (realMobius a b c d z) = (Real.exp (2 * ell) : ℂ) * crossRatio c x y z := by
    have expRatio : E / F = Real.exp (2 * ell) := by
      dsimp [E, F]
      rw [← Real.exp_sub, show ell - -ell = 2 * ell by ring]
    have den := fraction_denominator_ne_zero (d := d) hc upper
    have subne := sub_real_ne_zero upper y
    have Fne : (F : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    simp only [crossRatio]
    have eigenE := fraction_sub_fixedPoint det hc rootE upper
    change realMobius a b c d z - (x : ℂ) = (E : ℂ) * (z - (x : ℂ)) /
      ((c : ℂ) * z + (d : ℂ)) at eigenE
    have eigenF := fraction_sub_fixedPoint det hc rootF upper
    change realMobius a b c d z - (y : ℂ) = (F : ℂ) * (z - (y : ℂ)) /
      ((c : ℂ) * z + (d : ℂ)) at eigenF
    rw [eigenE, eigenF, ← expRatio, Complex.ofReal_div]
    field_simp [den, subne, Fne]
  refine ⟨fun z => logCoordinate ell (crossRatio c x y z), ?_, ?_, ?_⟩
  · intro z hz
    have upper : 0 < z.im := hz
    have analyticCross : AnalyticAt ℂ (crossRatio c x y) z :=
      analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).div
        (analyticAt_id.sub analyticAt_const) (sub_real_ne_zero upper y))
    have analyticLog := analyticCross.clog (Complex.mem_slitPlane_iff.mpr
      (Or.inr (upperImage z upper).ne'))
    exact analyticAt_const.mul (analyticLog.sub analyticAt_const)
  · intro z upper
    exact logCoordinate_re_lt ellPos (upperImage z upper)
  · intro z upper
    have nonzero : crossRatio c x y z ≠ 0 := by
      intro eq
      simpa [eq] using upperImage z upper
    change logCoordinate ell (crossRatio c x y (realMobius a b c d z)) =
      logCoordinate ell (crossRatio c x y z) + (2 * (Real.pi : ℂ)) * I
    rw [dilation z upper, logCoordinate_dilation ellPos nonzero]

private theorem int_lowerEntry_ne_zero (g : SL(2, ℤ))
    (hyperbolic : 2 < (g : Matrix (Fin 2) (Fin 2) ℤ).trace.natAbs) : g 1 0 ≠ 0 := by
  intro zero
  have det := Matrix.SpecialLinearGroup.det_coe g
  rw [Matrix.det_fin_two] at det
  change g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 at det
  rw [zero, mul_zero, sub_zero] at det
  have mags : (g 0 0).natAbs * (g 1 1).natAbs = 1 := by
    rw [← Int.natAbs_mul, det]
    rfl
  have first : (g 0 0).natAbs = 1 := Nat.eq_one_of_dvd_one ⟨_, mags.symm⟩
  have last : (g 1 1).natAbs = 1 := Nat.eq_one_of_dvd_one ⟨_, by rw [mul_comm, mags]⟩
  rw [Matrix.trace_fin_two] at hyperbolic
  change 2 < (g 0 0 + g 1 1).natAbs at hyperbolic
  omega

/-- A hyperbolic integral deck transformation admits the sharp strip
coordinate. Changing the sign of all four entries preserves the original
action; only its trace is changed to the positive magnitude. -/
theorem int_deck_has_strip_coordinate (g : SL(2, ℤ))
    (hyperbolic : 2 < (g : Matrix (Fin 2) (Fin 2) ℤ).trace.natAbs) :
    ∃ coordinate : ℂ → ℂ,
      AnalyticOnNhd ℂ coordinate {z | 0 < z.im} ∧
      (∀ z : ℍ, |(coordinate (z : ℂ)).re| <
        Real.pi ^ 2 / (2 * Real.arcosh (((g : Matrix (Fin 2) (Fin 2) ℤ).trace.natAbs : ℝ) / 2))) ∧
      (∀ z : ℍ, coordinate ((g • z : ℍ) : ℂ) = coordinate (z : ℂ) + (2 * (Real.pi : ℂ)) * I) := by
  let a : ℝ := (g 0 0 : ℤ)
  let b : ℝ := (g 0 1 : ℤ)
  let c : ℝ := (g 1 0 : ℤ)
  let d : ℝ := (g 1 1 : ℤ)
  let magnitude : ℝ := (g : Matrix (Fin 2) (Fin 2) ℤ).trace.natAbs
  let ell := Real.arcosh (magnitude / 2)
  let sign : ℝ := if 0 ≤ a + d then 1 else -1
  have signSquare : sign * sign = 1 := by
    dsimp only [sign]
    split <;> norm_num
  have signNonzero : sign ≠ 0 := by
    intro zero
    simp [zero] at signSquare
  have det : a * d - b * c = 1 := by
    have h := Matrix.SpecialLinearGroup.det_coe g
    rw [Matrix.det_fin_two] at h
    dsimp only [a, b, c, d]
    exact_mod_cast h
  have signedDet : (sign * a) * (sign * d) - (sign * b) * (sign * c) = 1 := by
    calc
      _ = (sign * sign) * (a * d - b * c) := by ring
      _ = 1 := by rw [signSquare, det, one_mul]
  have cNe : c ≠ 0 := by
    dsimp only [c]
    exact_mod_cast int_lowerEntry_ne_zero g hyperbolic
  have magnitudeEQ : magnitude = |a + d| := by
    have h := Int.natCast_natAbs (g : Matrix (Fin 2) (Fin 2) ℤ).trace
    dsimp only [magnitude, a, d]
    rw [Matrix.trace_fin_two] at h ⊢
    have castH := congrArg (fun n : ℤ => (n : ℝ)) h
    simpa only [Int.cast_natCast, Int.cast_abs, Int.cast_add] using castH
  have signedTrace : sign * a + sign * d = magnitude := by
    rw [magnitudeEQ, ← mul_add]
    dsimp only [sign]
    split_ifs with nonneg
    · simp [abs_of_nonneg nonneg]
    · simp [abs_of_neg (lt_of_not_ge nonneg)]
  have magnitudeGT : (2 : ℝ) < magnitude := by
    dsimp only [magnitude]
    exact_mod_cast hyperbolic
  have ellPos : 0 < ell := Real.arcosh_pos (by linarith : 1 < magnitude / 2)
  have trace : 2 * Real.cosh ell = sign * a + sign * d := by
    rw [signedTrace, Real.cosh_arcosh (by linarith : 1 ≤ magnitude / 2)]
    ring
  obtain ⟨coordinate, analytic, range, period⟩ :=
    real_mobius_has_strip_coordinate signedDet (mul_ne_zero signNonzero cNe) ellPos trace
  refine ⟨coordinate, analytic, fun z => range z z.im_pos, ?_⟩
  intro z
  have eqFraction : ((g • z : ℍ) : ℂ) =
      realMobius (sign * a) (sign * b) (sign * c) (sign * d) (z : ℂ) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    change realMobius a b c d (z : ℂ) = _
    symm
    calc
      _ = ((sign : ℂ) * ((a : ℂ) * z + (b : ℂ))) /
          ((sign : ℂ) * ((c : ℂ) * z + (d : ℂ))) := by
        unfold realMobius
        push_cast
        congr 1 <;> ring
      _ = _ := mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr signNonzero)
  rw [eqFraction]
  exact period z z.im_pos

end

end KiwiLean.R400.BEAnnulus
