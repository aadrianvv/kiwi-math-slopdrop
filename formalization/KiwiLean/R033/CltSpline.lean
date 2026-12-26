import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/-! An elementary compact-transition test for a Lindeberg replacement.
The positive-part cubic has a uniform third-order remainder, even when
the increment crosses its knot. No smooth-density hypothesis on either
summand is used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Real Set
def posCube (x:ℝ):ℝ:=(max x 0)^3
def posFirst (x:ℝ):ℝ:=3*(max x 0)^2
def posSecond (x:ℝ):ℝ:=3*max x 0
theorem posCube_remainder (x h:ℝ):
    |posCube (x+h)-posCube x-posFirst x*h-posSecond x*h^2|≤|h|^3:=by
  by_cases a:0≤x
  · rw [posCube,posCube,posFirst,posSecond,max_eq_left a]
    by_cases b:0≤x+h
    · rw [max_eq_left b,show (x+h)^3-x^3-3*x^2*h-3*x*h^2=h^3 by ring,abs_pow]
    · have h0:h≤0:=by linarith only [a,le_of_not_ge b]
      rw [max_eq_right (le_of_not_ge b),zero_pow (by decide : 3≠0),abs_of_nonpos h0,abs_le]
      have m:0≤ -(x+h):=by linarith only [le_of_not_ge b]
      have n:|x+h|^3≤|h|^3:=by
        rw [abs_of_nonpos (le_of_not_ge b),abs_of_nonpos h0]
        exact pow_le_pow_left₀ m (by linarith only [a]) _
      rw [abs_of_nonpos (le_of_not_ge b),abs_of_nonpos h0] at n
      constructor <;> nlinarith only [n,pow_nonneg m 3,pow_nonneg (neg_nonneg.mpr h0) 3]
  · have x0:=le_of_not_ge a
    rw [posCube,posCube,posFirst,posSecond,max_eq_right x0]
    simp only [zero_pow (by decide : 3≠0),zero_pow (by decide : 2≠0),mul_zero,zero_mul,sub_zero]
    by_cases b:0≤x+h
    · have h0:0≤h:=by linarith only [b,x0]
      rw [max_eq_left b,abs_of_nonneg (pow_nonneg b 3),abs_of_nonneg h0]
      exact pow_le_pow_left₀ b (by linarith only [x0]) _
    · rw [max_eq_right (le_of_not_ge b),zero_pow (by decide : 3≠0),abs_zero];positivity

def thirdDiff (f:ℝ→ℝ) (x:ℝ):ℝ:=f x-3*f (x-1)+3*f (x-2)-f (x-3)
def smoothStep (x:ℝ):ℝ:=thirdDiff posCube x/6
theorem smoothStep_bounds (x:ℝ):0≤smoothStep x ∧ smoothStep x≤1:=by
  unfold smoothStep thirdDiff posCube
  by_cases h0:0≤x
  · rw [max_eq_left h0]
    by_cases h1:1≤x
    · rw [max_eq_left (sub_nonneg.mpr h1)]
      by_cases h2:2≤x
      · rw [max_eq_left (sub_nonneg.mpr h2)]
        by_cases h3:3≤x
        · rw [max_eq_left (sub_nonneg.mpr h3)];constructor <;> nlinarith
        · have u:0≤3-x:=by linarith only [le_of_not_ge h3]
          have v:3-x≤1:=by linarith only [h2]
          rw [max_eq_right (by linarith only [u] : x-3≤0)]
          constructor <;>nlinarith only [pow_nonneg u 3,pow_le_pow_left₀ u v 3]
      · have a:0≤x-1:=sub_nonneg.mpr h1
        have b:0≤2-x:=by linarith only [le_of_not_ge h2]
        rw [max_eq_right (by linarith only [b] : x-2≤0),max_eq_right (by linarith only [b] : x-3≤0)]
        constructor <;> nlinarith only [a,b,mul_nonneg (sq_nonneg (x-1)) b,mul_nonneg (sq_nonneg (2-x)) a,
          sq_nonneg (x-1),sq_nonneg (2-x)]
    · have b:x≤1:=le_of_not_ge h1
      rw [max_eq_right (by linarith only [b] : x-1≤0),max_eq_right (by linarith only [b] : x-2≤0),
        max_eq_right (by linarith only [b] : x-3≤0)]
      constructor <;> nlinarith only [pow_nonneg h0 3,pow_le_pow_left₀ h0 b 3]
  · have b:=le_of_not_ge h0
    rw [max_eq_right b,max_eq_right (by linarith only [b] : x-1≤0),max_eq_right (by linarith only [b] : x-2≤0),
      max_eq_right (by linarith only [b] : x-3≤0)]
    norm_num
theorem smoothStep_zero {x:ℝ} (h:x≤0):smoothStep x=0:=by
  unfold smoothStep thirdDiff posCube
  rw [max_eq_right h,max_eq_right (by linarith only [h] : x-1≤0),max_eq_right (by linarith only [h] : x-2≤0),
      max_eq_right (by linarith only [h] : x-3≤0)]
  norm_num
theorem smoothStep_one {x:ℝ} (h:3≤x):smoothStep x=1:=by
  unfold smoothStep thirdDiff posCube
  rw [max_eq_left (by linarith only [h] : 0≤x),max_eq_left (by linarith only [h] : 0≤x-1),
      max_eq_left (by linarith only [h] : 0≤x-2),max_eq_left (sub_nonneg.mpr h)]
  ring
#print axioms posCube_remainder
#print axioms smoothStep_bounds
end KiwiLean.R033
