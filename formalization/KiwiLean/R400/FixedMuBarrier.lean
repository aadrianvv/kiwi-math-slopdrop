module

public import KiwiLean.R400.FixedMuArithmetic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# The actual rational fixed-count barrier and its entire boundary

The input rational function is the one written in FIXED-COUNTS §6.
Use its two symmetric pairs of real poles to compute its real part
on the vertical boundary. The reflected coordinate 1/(2z) moves
each pair to the reciprocal pair. Positivity of the exact polynomial
certifies the bound on the whole boundary, including non-integer y.
-/

namespace KiwiLean.R400.FixedMuBarrier

open FixedMuArithmetic
noncomputable section

def poleTerm (a : ℝ) (z : ℂ) : ℂ := z / (z^2 - (a : ℂ)^2)

def involution (z : ℂ) : ℂ := 1 / (2 * z)

def sourceU (z : ℂ) : ℂ :=
  (89384 * z - 1498 * poleTerm (3/2) z + 76396 * poleTerm 2 z) / 100000

def sourceW (z : ℂ) : ℝ := (sourceU z + sourceU (involution z)).re

def boundaryPoint (y : ℝ) : ℂ := 1 + Complex.I * (y : ℂ)

def realPoleTerm (a s : ℝ) : ℝ :=
  ((1-a) / ((1-a)^2+s) + (1+a)/((1+a)^2+s))/2

private theorem poleTerm_split {a : ℝ} {z : ℂ}
    (h₁ : z - (a : ℂ) ≠ 0) (h₂ : z + (a : ℂ) ≠ 0) :
    poleTerm a z = (1 / (z - (a : ℂ)) + 1 / (z + (a : ℂ))) / 2 := by
  unfold poleTerm
  rw [show z^2 - (a : ℂ)^2 = (z-(a:ℂ))*(z+(a:ℂ)) by ring]
  field_simp [h₁,h₂]
  ring

private theorem boundary_sq_den_ne {a : ℝ} (notOne : a ≠ 1) (notNegOne : a ≠ -1) (y : ℝ) :
    (boundaryPoint y)^2 - (a : ℂ)^2 ≠ 0 := by
  rw [show (boundaryPoint y)^2 - (a : ℂ)^2 =
    (boundaryPoint y - (a : ℂ)) * (boundaryPoint y + (a : ℂ)) by ring]
  apply mul_ne_zero
  · intro h
    have re := congrArg Complex.re h
    simp [boundaryPoint, Complex.mul_re, Complex.sub_re] at re
    apply notOne
    linarith
  · intro h
    have re := congrArg Complex.re h
    simp [boundaryPoint, Complex.mul_re, Complex.add_re] at re
    apply notNegOne
    linarith

theorem poleTerm_boundary_re {a : ℝ} (notOne : a ≠ 1) (notNegOne : a ≠ -1) (y : ℝ) :
    (poleTerm a (boundaryPoint y)).re = realPoleTerm a (y^2) := by
  have both := (mul_ne_zero_iff.mp (show
      (boundaryPoint y - (a : ℂ)) * (boundaryPoint y + (a : ℂ)) ≠ 0 from by
    rw [← show (boundaryPoint y)^2 - (a : ℂ)^2 =
      (boundaryPoint y - (a : ℂ)) * (boundaryPoint y + (a : ℂ)) by ring]
    exact boundary_sq_den_ne notOne notNegOne y))
  rw [poleTerm_split both.1 both.2]
  unfold realPoleTerm
  simp [boundaryPoint, Complex.add_re, Complex.sub_re, Complex.add_im,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.normSq, pow_two]

theorem involution_boundary_re (y : ℝ) :
    (involution (boundaryPoint y)).re = 1 / (2 * (1 + y^2)) := by
  unfold involution boundaryPoint
  simp [Complex.normSq, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im]
  have nz : (1 : ℝ) + y^2 ≠ 0 := by positivity
  field_simp [nz]

private theorem poleTerm_involution {a : ℝ} {z : ℂ} (ha : a ≠ 0) (hz : z ≠ 0) :
    poleTerm a (involution z) = -(1 / (2 * (a : ℂ)^2)) * poleTerm (1/(2*a)) z := by
  let b : ℂ := ↑(1 / (2*a) : ℝ)
  have bEq : b = 1 / (2 * (a : ℂ)) := by push_cast [b]; norm_num
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have denominator : (involution z)^2 - (a:ℂ)^2 =
      -((a:ℂ)^2) / z^2 * (z^2 - b^2) := by
    rw [bEq]
    unfold involution
    field_simp [haC,hz]
    ring
  unfold poleTerm
  rw [denominator]
  change involution z / (-((a:ℂ)^2)/z^2*(z^2-b^2)) =
    -(1/(2*(a:ℂ)^2))*(z/(z^2-b^2))
  unfold involution
  field_simp [haC,hz]

theorem involution_involutive {z : ℂ} (hz : z ≠ 0) : involution (involution z) = z := by
  unfold involution
  field_simp [hz]

theorem sourceW_involution {z : ℂ} (hz : z ≠ 0) : sourceW (involution z) = sourceW z := by
  unfold sourceW
  rw [involution_involutive hz, add_comm]

/-- The real form of W₀ on z=1+iy, with s=y². -/
def boundaryExpression (s : ℝ) : ℝ :=
  (89384 * (1 + 1/(2*(s+1))) -
    1498 * ((-1)/(4*s+1) + 5/(4*s+25) - (2/9) * (3/(9*s+4)+6/(9*s+16))) +
    76396 * (((-1)/(s+1)+3/(s+9))/2 - (1/8) * (6/(16*s+9)+10/(16*s+25)))) / 100000

private theorem realPoleTerm_three_halves (s : ℝ) (hs : 0 ≤ s) :
    realPoleTerm (3/2) s = (-1)/(4*s+1) + 5/(4*s+25) := by
  have q₁ : (4*s+1 : ℝ) ≠ 0 := by positivity
  have q₂ : (4*s+25 : ℝ) ≠ 0 := by positivity
  have q₃ : (1/4+s : ℝ) ≠ 0 := by positivity
  have q₄ : (25/4+s : ℝ) ≠ 0 := by positivity
  unfold realPoleTerm
  norm_num
  field_simp [q₁,q₂,q₃,q₄]
  ring

private theorem realPoleTerm_two (s : ℝ) :
    realPoleTerm 2 s = ((-1)/(s+1)+3/(s+9))/2 := by
  unfold realPoleTerm
  norm_num
  rw [add_comm s 1, add_comm s 9]

private theorem realPoleTerm_third (s : ℝ) (hs : 0 ≤ s) :
    realPoleTerm (1/3) s = 3/(9*s+4)+6/(9*s+16) := by
  have q₁ : (9*s+4 : ℝ) ≠ 0 := by positivity
  have q₂ : (9*s+16 : ℝ) ≠ 0 := by positivity
  have q₃ : (4/9+s : ℝ) ≠ 0 := by positivity
  have q₄ : (16/9+s : ℝ) ≠ 0 := by positivity
  unfold realPoleTerm
  norm_num
  field_simp [q₁,q₂,q₃,q₄]
  ring

private theorem realPoleTerm_quarter (s : ℝ) (hs : 0 ≤ s) :
    realPoleTerm (1/4) s = 6/(16*s+9)+10/(16*s+25) := by
  have q₁ : (16*s+9 : ℝ) ≠ 0 := by positivity
  have q₂ : (16*s+25 : ℝ) ≠ 0 := by positivity
  have q₃ : (9/16+s : ℝ) ≠ 0 := by positivity
  have q₄ : (25/16+s : ℝ) ≠ 0 := by positivity
  unfold realPoleTerm
  norm_num
  field_simp [q₁,q₂,q₃,q₄]
  ring

theorem sourceU_re (z : ℂ) :
    (sourceU z).re = (89384 * z.re - 1498 * (poleTerm (3/2) z).re +
      76396 * (poleTerm 2 z).re) / 100000 := by
  unfold sourceU
  rw [Complex.div_ofNat_re]
  simp [Complex.add_re, Complex.sub_re, Complex.mul_re]

theorem sourceW_on_boundary (y : ℝ) : sourceW (boundaryPoint y) = boundaryExpression (y^2) := by
  let z := boundaryPoint y
  have zNZ : z ≠ 0 := by
    intro eq
    have rr := congrArg Complex.re eq
    simp [z, boundaryPoint, Complex.mul_re] at rr
  have first : poleTerm (3/2) (involution z) = ((-(2/9 : ℝ) : ℝ) : ℂ) * poleTerm (1/3) z := by
    have arg : (1/(2*(3/2)) : ℝ) = 1/3 := by norm_num
    have fac : -(1 / (2 * ((3/2 : ℝ) : ℂ)^2)) = ((-(2/9 : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    have eq := poleTerm_involution (a := 3/2) (by norm_num) zNZ
    rwa [arg, fac] at eq
  have second : poleTerm 2 (involution z) = ((-(1/8 : ℝ) : ℝ) : ℂ) * poleTerm (1/4) z := by
    have arg : (1/(2*2) : ℝ) = 1/4 := by norm_num
    have fac : -(1 / (2 * ((2 : ℝ) : ℂ)^2)) = ((-(1/8 : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    have eq := poleTerm_involution (a := 2) (by norm_num) zNZ
    rwa [arg, fac] at eq
  change sourceW z = _
  rw [sourceW, Complex.add_re, sourceU_re, sourceU_re, first, second]
  have zRe : z.re = 1 := by simp [z, boundaryPoint, Complex.mul_re]
  have bridge (a : ℝ) (h₁ : a ≠ 1) (h₂ : a ≠ -1) :
      (poleTerm a z).re = realPoleTerm a (y^2) := poleTerm_boundary_re h₁ h₂ y
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, zRe]
  rw [bridge (3/2) (by norm_num) (by norm_num), bridge 2 (by norm_num) (by norm_num),
    bridge (1/3) (by norm_num) (by norm_num), bridge (1/4) (by norm_num) (by norm_num),
    show (involution z).re = 1 / (2*(1+y^2)) from involution_boundary_re y,
    realPoleTerm_three_halves _ (sq_nonneg _), realPoleTerm_two,
    realPoleTerm_third _ (sq_nonneg _), realPoleTerm_quarter _ (sq_nonneg _)]
  unfold boundaryExpression
  norm_num
  rw [add_comm (y^2) 1]
  ring

def boundaryDenominator (s : ℝ) : ℝ :=
  25000*(s+1)*(s+9)*(4*s+1)*(4*s+25)*(9*s+4)*(9*s+16)*(16*s+9)*(16*s+25)

theorem boundary_deficit_eq (s : ℝ) (hs : 0 ≤ s) :
    1 - boundaryExpression s = boundaryNumerator s / boundaryDenominator s := by
  have a : s + 1 ≠ 0 := by positivity
  have b : s + 9 ≠ 0 := by positivity
  have c : 4*s + 1 ≠ 0 := by positivity
  have d : 4*s + 25 ≠ 0 := by positivity
  have e : 9*s + 4 ≠ 0 := by positivity
  have f : 9*s + 16 ≠ 0 := by positivity
  have g : 16*s + 9 ≠ 0 := by positivity
  have h : 16*s + 25 ≠ 0 := by positivity
  unfold boundaryExpression boundaryNumerator boundaryDenominator
  field_simp [a,b,c,d,e,f,g,h]
  ring

theorem sourceW_boundary_lt_one (y : ℝ) : sourceW (boundaryPoint y) < 1 := by
  rw [sourceW_on_boundary]
  have h := boundary_deficit_eq (y^2) (sq_nonneg _)
  have den : 0 < boundaryDenominator (y^2) := by unfold boundaryDenominator; positivity
  have pos := div_pos (boundaryNumerator_pos (sq_nonneg y)) den
  linarith

/-- The algebraic center identity in §6, no floating point values. -/
theorem sourceW_center_eq : sourceW ((Real.sqrt 2 / 2 : ℝ) : ℂ) = centerValue := by
  let x : ℝ := Real.sqrt 2 / 2
  have xPos : 0 < x := by unfold x; positivity
  have sq : x^2 = 1/2 := by
    unfold x
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have xFix : involution (x : ℂ) = (x : ℂ) := by
    apply (div_eq_iff (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr xPos.ne'))).mpr
    have qs : (x : ℂ)^2 = 1/2 := by
      rw [← Complex.ofReal_pow, sq]
      push_cast
      rfl
    linear_combination -2 * qs
  change sourceW (x : ℂ) = _
  unfold sourceW
  rw [xFix]
  have rr : sourceU (x : ℂ) =
      ((89384 * x - 1498 * (x/(x^2-(3/2)^2)) + 76396 * (x/(x^2-2^2)))/100000 : ℝ) := by
    unfold sourceU poleTerm
    push_cast
    rfl
  rw [rr, ← Complex.ofReal_add, Complex.ofReal_re, sq]
  unfold centerValue x
  ring

theorem sourceW_center_gt : (96749 : ℝ) / 100000 < sourceW ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
  rw [sourceW_center_eq]
  exact centerValue_gt

end
end KiwiLean.R400.FixedMuBarrier
