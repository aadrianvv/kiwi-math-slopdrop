import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Kemeny barbell parameter comparison

The rational objective from the resistance formula in S0007's parameter manuscript.
This file proves exact finite parameter-improvement comparisons near the
asymptotically balanced regime. The resistance formula and the arbitrary graph
shape and concentration results are distinct obligations.
-/
namespace KiwiLean.S0007
noncomputable section

def mass (a : ℝ) : ℝ := a^2 - a + 1

def fromTerminal (a : ℝ) : ℝ := 2 * (a-1)^2 / a

def inside (a : ℝ) : ℝ :=
  (mass a ^ 2 - a^2 - (a-1)^3) / a

def resistanceNumerator (a b I : ℝ) : ℝ :=
  (I+1) * mass a * mass b +
  fromTerminal a * mass b + fromTerminal b * mass a +
  inside a + inside b + (mass a + mass b) * I * (I+1) +
  2*I*(fromTerminal a + fromTerminal b) + (2/3)*I*(I+1)*(I-1)

/-- The normalized resistance expression (1) in the manuscript. -/
def objective (a b I : ℝ) : ℝ :=
  resistanceNumerator a b I / (mass a + mass b + 2*I)

/-- Clear the denominators 3ab, retaining a polynomial numerator. -/
def num (a b I : ℝ) : ℝ :=
  3*a*b*((I+1)*mass a*mass b + (mass a + mass b)*I*(I+1)) +
  6*b*(a-1)^2*mass b + 6*a*(b-1)^2*mass a +
  3*b*(mass a ^ 2 - a^2 - (a-1)^3) +
  3*a*(mass b ^ 2 - b^2 - (b-1)^3) +
  12*b*I*(a-1)^2 + 12*a*I*(b-1)^2 +
  2*a*b*I*(I+1)*(I-1)

def den (a b I : ℝ) : ℝ := 3*a*b*(mass a + mass b + 2*I)

theorem mass_pos (a : ℝ) : 0 < mass a := by
  unfold mass
  nlinarith [sq_nonneg (a - 1/2)]

theorem den_pos {a b I : ℝ} (ha : 0 < a) (hb : 0 < b) (hI : 0 ≤ I) :
    0 < den a b I := by
  have hma := mass_pos a
  have hmb := mass_pos b
  unfold den
  positivity

theorem objective_eq {a b I : ℝ} (ha : 0 < a) (hb : 0 < b) (hI : 0 ≤ I) :
    objective a b I = num a b I / den a b I := by
  have hm : 0 < mass a + mass b + 2*I := by
    linarith [mass_pos a, mass_pos b]
  unfold objective resistanceNumerator fromTerminal inside num den
  field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hm]
  ring

/-- Cross-multiplied difference between two admissible triples. -/
def gain (a b I a' b' I' : ℝ) : ℝ :=
  num a' b' I' * den a b I - num a b I * den a' b' I'

theorem gain_improves {a b I a' b' I' : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hI : 0 ≤ I)
    (ha' : 0 < a') (hb' : 0 < b') (hI' : 0 ≤ I')
    (h : 0 < gain a b I a' b' I') :
    objective a b I < objective a' b' I' := by
  rw [objective_eq ha hb hI, objective_eq ha' hb' hI']
  rw [div_lt_div_iff₀ (den_pos ha hb hI) (den_pos ha' hb' hI')]
  unfold gain at h
  linarith

theorem objective_symm (a b I : ℝ) : objective a b I = objective b a I := by
  unfold objective resistanceNumerator
  congr 1 <;> ring


set_option maxHeartbeats 0 in
/-- Exact polynomial certificate after the indicated nonnegative substitution. -/
theorem balance_gain (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < gain (z+x+1) (z+x+y+3) (2*z) (z+x+2) (z+x+y+2) (2*z) := by
  have hcert : 0 < (((108 * z + 54) * x^8 + ((432 * z + 216) * y + (864 * z^2 + 1944 * z + 828)) * x^7 + ((684 * z + 342) * y^2 + (3024 * z^2 + 6660 * z + 2826) * y + (3024 * z^3 + 12240 * z^2 + 15012 * z + 5472)) * x^6 + ((540 * z + 270) * y^3 + (4104 * z^2 + 8820 * z + 3726) * y^2 + (9072 * z^3 + 35856 * z^2 + 43128 * z + 15606) * y + (6048 * z^4 + 35640 * z^3 + 74268 * z^2 + 65088 * z + 20268)) * x^5 + ((216 * z + 108) * y^4 + (2700 * z^2 + 5634 * z + 2367) * y^3 + (10260 * z^3 + 39402 * z^2 + 46350 * z + 16641) * y^2 + (15120 * z^4 + 86940 * z^3 + 176994 * z^2 + 152262 * z + 46908) * y + (7560 * z^5 + 58860 * z^4 + 174948 * z^3 + 250128 * z^2 + 172740 * z + 45936)) * x^4 + ((36 * z + 18) * y^5 + (864 * z^2 + 1728 * z + 720) * y^4 + (5400 * z^3 + 19980 * z^2 + 22860 * z + 8136) * y^3 + (13680 * z^4 + 76248 * z^3 + 150876 * z^2 + 127044 * z + 38610) * y^2 + (15120 * z^5 + 114840 * z^4 + 332832 * z^3 + 464940 * z^2 + 315060 * z + 82422) * y + (6048 * z^6 + 58824 * z^5 + 228372 * z^4 + 457536 * z^3 + 502248 * z^2 + 285432 * z + 64728)) * x^3 + ((108 * z^2 + 198 * z + 81) * y^5 + (1296 * z^3 + 4536 * z^2 + 4968 * z + 1746) * y^4 + (5400 * z^4 + 28836 * z^3 + 54954 * z^2 + 45000 * z + 13392) * y^3 + (10260 * z^5 + 75402 * z^4 + 211596 * z^3 + 287190 * z^2 + 190002 * z + 48393) * y^2 + (9072 * z^6 + 86076 * z^5 + 325422 * z^4 + 635196 * z^3 + 680724 * z^2 + 378258 * z + 83412) * y + (3024 * z^7 + 35424 * z^6 + 170316 * z^5 + 440640 * z^4 + 668568 * z^3 + 594504 * z^2 + 282804 * z + 54234)) * x^2 + ((108 * z^3 + 342 * z^2 + 342 * z + 117) * y^5 + (864 * z^4 + 4320 * z^3 + 7776 * z^2 + 6084 * z + 1710) * y^4 + (2700 * z^5 + 18918 * z^4 + 50796 * z^3 + 66312 * z^2 + 42336 * z + 10143) * y^3 + (4104 * z^6 + 37620 * z^5 + 137334 * z^4 + 259236 * z^3 + 269214 * z^2 + 144450 * z + 30024) * y^2 + (3024 * z^7 + 34560 * z^6 + 161640 * z^5 + 406590 * z^4 + 600252 * z^3 + 519330 * z^2 + 238836 * z + 43362) * y + (864 * z^8 + 11880 * z^7 + 68244 * z^6 + 216576 * z^5 + 420012 * z^4 + 511080 * z^3 + 376032 * z^2 + 148836 * z + 23400)) * x + ((36 * z^4 + 162 * z^3 + 261 * z^2 + 189 * z + 36) * y^5 + (216 * z^5 + 1404 * z^4 + 3528 * z^3 + 4338 * z^2 + 2574 * z + 468) * y^4 + (540 * z^6 + 4698 * z^5 + 16335 * z^4 + 29448 * z^3 + 29232 * z^2 + 14607 * z + 2484) * y^3 + (684 * z^7 + 7542 * z^6 + 33990 * z^5 + 82449 * z^4 + 117438 * z^3 + 97497 * z^2 + 41784 * z + 6480) * y^2 + (432 * z^8 + 5796 * z^7 + 32358 * z^6 + 99678 * z^5 + 187680 * z^4 + 221574 * z^3 + 156864 * z^2 + 58026 * z + 7956) * y + (108 * z^9 + 1710 * z^8 + 11436 * z^7 + 42960 * z^6 + 101220 * z^5 + 156072 * z^4 + 155652 * z^3 + 93450 * z^2 + 29016 * z + 3240))) : ℝ) := by positivity
  calc
    0 < ((y+1)) * (((108 * z + 54) * x^8 + ((432 * z + 216) * y + (864 * z^2 + 1944 * z + 828)) * x^7 + ((684 * z + 342) * y^2 + (3024 * z^2 + 6660 * z + 2826) * y + (3024 * z^3 + 12240 * z^2 + 15012 * z + 5472)) * x^6 + ((540 * z + 270) * y^3 + (4104 * z^2 + 8820 * z + 3726) * y^2 + (9072 * z^3 + 35856 * z^2 + 43128 * z + 15606) * y + (6048 * z^4 + 35640 * z^3 + 74268 * z^2 + 65088 * z + 20268)) * x^5 + ((216 * z + 108) * y^4 + (2700 * z^2 + 5634 * z + 2367) * y^3 + (10260 * z^3 + 39402 * z^2 + 46350 * z + 16641) * y^2 + (15120 * z^4 + 86940 * z^3 + 176994 * z^2 + 152262 * z + 46908) * y + (7560 * z^5 + 58860 * z^4 + 174948 * z^3 + 250128 * z^2 + 172740 * z + 45936)) * x^4 + ((36 * z + 18) * y^5 + (864 * z^2 + 1728 * z + 720) * y^4 + (5400 * z^3 + 19980 * z^2 + 22860 * z + 8136) * y^3 + (13680 * z^4 + 76248 * z^3 + 150876 * z^2 + 127044 * z + 38610) * y^2 + (15120 * z^5 + 114840 * z^4 + 332832 * z^3 + 464940 * z^2 + 315060 * z + 82422) * y + (6048 * z^6 + 58824 * z^5 + 228372 * z^4 + 457536 * z^3 + 502248 * z^2 + 285432 * z + 64728)) * x^3 + ((108 * z^2 + 198 * z + 81) * y^5 + (1296 * z^3 + 4536 * z^2 + 4968 * z + 1746) * y^4 + (5400 * z^4 + 28836 * z^3 + 54954 * z^2 + 45000 * z + 13392) * y^3 + (10260 * z^5 + 75402 * z^4 + 211596 * z^3 + 287190 * z^2 + 190002 * z + 48393) * y^2 + (9072 * z^6 + 86076 * z^5 + 325422 * z^4 + 635196 * z^3 + 680724 * z^2 + 378258 * z + 83412) * y + (3024 * z^7 + 35424 * z^6 + 170316 * z^5 + 440640 * z^4 + 668568 * z^3 + 594504 * z^2 + 282804 * z + 54234)) * x^2 + ((108 * z^3 + 342 * z^2 + 342 * z + 117) * y^5 + (864 * z^4 + 4320 * z^3 + 7776 * z^2 + 6084 * z + 1710) * y^4 + (2700 * z^5 + 18918 * z^4 + 50796 * z^3 + 66312 * z^2 + 42336 * z + 10143) * y^3 + (4104 * z^6 + 37620 * z^5 + 137334 * z^4 + 259236 * z^3 + 269214 * z^2 + 144450 * z + 30024) * y^2 + (3024 * z^7 + 34560 * z^6 + 161640 * z^5 + 406590 * z^4 + 600252 * z^3 + 519330 * z^2 + 238836 * z + 43362) * y + (864 * z^8 + 11880 * z^7 + 68244 * z^6 + 216576 * z^5 + 420012 * z^4 + 511080 * z^3 + 376032 * z^2 + 148836 * z + 23400)) * x + ((36 * z^4 + 162 * z^3 + 261 * z^2 + 189 * z + 36) * y^5 + (216 * z^5 + 1404 * z^4 + 3528 * z^3 + 4338 * z^2 + 2574 * z + 468) * y^4 + (540 * z^6 + 4698 * z^5 + 16335 * z^4 + 29448 * z^3 + 29232 * z^2 + 14607 * z + 2484) * y^3 + (684 * z^7 + 7542 * z^6 + 33990 * z^5 + 82449 * z^4 + 117438 * z^3 + 97497 * z^2 + 41784 * z + 6480) * y^2 + (432 * z^8 + 5796 * z^7 + 32358 * z^6 + 99678 * z^5 + 187680 * z^4 + 221574 * z^3 + 156864 * z^2 + 58026 * z + 7956) * y + (108 * z^9 + 1710 * z^8 + 11436 * z^7 + 42960 * z^6 + 101220 * z^5 + 156072 * z^4 + 155652 * z^3 + 93450 * z^2 + 29016 * z + 3240))) : ℝ) := by positivity
    _ = gain (z+x+1) (z+x+y+3) (2*z) (z+x+2) (z+x+y+2) (2*z) := by
      unfold gain num den mass
      ring


set_option maxHeartbeats 0 in
/-- Exact polynomial certificate after the indicated nonnegative substitution. -/
theorem even_up_gain (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < gain (x+3) (x+3) (x+y+5) (x+4) (x+4) (x+y+3) := by
  have hcert : 0 < ((3 * y * x^6 + (60 * y + 1) * x^5 + (6 * y^2 + 510 * y + 22) * x^4 + (84 * y^2 + 2379 * y + 218) * x^3 + (4 * y^3 + 456 * y^2 + 6500 * y + 1145) * x^2 + (28 * y^3 + 1140 * y^2 + 9992 * y + 3054) * x + (48 * y^3 + 1110 * y^2 + 6840 * y + 3240)) : ℝ) := by positivity
  calc
    0 < ((12*(x+3)*(x+2)*(x+4))) * ((3 * y * x^6 + (60 * y + 1) * x^5 + (6 * y^2 + 510 * y + 22) * x^4 + (84 * y^2 + 2379 * y + 218) * x^3 + (4 * y^3 + 456 * y^2 + 6500 * y + 1145) * x^2 + (28 * y^3 + 1140 * y^2 + 9992 * y + 3054) * x + (48 * y^3 + 1110 * y^2 + 6840 * y + 3240)) : ℝ) := by positivity
    _ = gain (x+3) (x+3) (x+y+5) (x+4) (x+4) (x+y+3) := by
      unfold gain num den mass
      ring


set_option maxHeartbeats 0 in
/-- Exact polynomial certificate after the indicated nonnegative substitution. -/
theorem even_down_gain (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < gain (x+y+4) (x+y+4) (x+2) (x+y+3) (x+y+3) (x+4) := by
  have hcert : 0 < (((3 * y + 3) * x^6 + (18 * y^2 + 78 * y + 59) * x^5 + (45 * y^3 + 339 * y^2 + 793 * y + 482) * x^4 + (60 * y^4 + 636 * y^3 + 2498 * y^2 + 4139 * y + 2077) * x^3 + (45 * y^5 + 609 * y^4 + 3330 * y^3 + 9081 * y^2 + 11831 * y + 4903) * x^2 + (18 * y^6 + 294 * y^5 + 2043 * y^4 + 7701 * y^3 + 16375 * y^2 + 17602 * y + 5826) * x + (3 * y^7 + 57 * y^6 + 477 * y^5 + 2277 * y^4 + 6669 * y^3 + 11733 * y^2 + 10590 * y + 2538)) : ℝ) := by positivity
  calc
    0 < ((12*(x+y+3)*(x+y+2)*(x+y+4))) * (((3 * y + 3) * x^6 + (18 * y^2 + 78 * y + 59) * x^5 + (45 * y^3 + 339 * y^2 + 793 * y + 482) * x^4 + (60 * y^4 + 636 * y^3 + 2498 * y^2 + 4139 * y + 2077) * x^3 + (45 * y^5 + 609 * y^4 + 3330 * y^3 + 9081 * y^2 + 11831 * y + 4903) * x^2 + (18 * y^6 + 294 * y^5 + 2043 * y^4 + 7701 * y^3 + 16375 * y^2 + 17602 * y + 5826) * x + (3 * y^7 + 57 * y^6 + 477 * y^5 + 2277 * y^4 + 6669 * y^3 + 11733 * y^2 + 10590 * y + 2538)) : ℝ) := by positivity
    _ = gain (x+y+4) (x+y+4) (x+2) (x+y+3) (x+y+3) (x+4) := by
      unfold gain num den mass
      ring


set_option maxHeartbeats 0 in
/-- Exact polynomial certificate after the indicated nonnegative substitution. -/
theorem odd_down_gain (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < gain (x+y+3) (x+y+4) (x+3) (x+y+3) (x+y+3) (x+4) := by
  have hcert : 0 < (((3 * y + 3) * x^6 + (18 * y^2 + 72 * y + 59) * x^5 + (45 * y^3 + 309 * y^2 + 703 * y + 488) * x^4 + (60 * y^4 + 576 * y^3 + 2144 * y^2 + 3617 * y + 2155) * x^3 + (45 * y^5 + 549 * y^4 + 2808 * y^3 + 7533 * y^2 + 10385 * y + 5281) * x^2 + (18 * y^6 + 264 * y^5 + 1701 * y^4 + 6195 * y^3 + 13405 * y^2 + 15736 * y + 6648) * x + (3 * y^7 + 51 * y^6 + 393 * y^5 + 1791 * y^4 + 5223 * y^3 + 9633 * y^2 + 9768 * y + 3198)) : ℝ) := by positivity
  calc
    0 < ((6*(x+y+3)^2*(x+y+2))) * (((3 * y + 3) * x^6 + (18 * y^2 + 72 * y + 59) * x^5 + (45 * y^3 + 309 * y^2 + 703 * y + 488) * x^4 + (60 * y^4 + 576 * y^3 + 2144 * y^2 + 3617 * y + 2155) * x^3 + (45 * y^5 + 549 * y^4 + 2808 * y^3 + 7533 * y^2 + 10385 * y + 5281) * x^2 + (18 * y^6 + 264 * y^5 + 1701 * y^4 + 6195 * y^3 + 13405 * y^2 + 15736 * y + 6648) * x + (3 * y^7 + 51 * y^6 + 393 * y^5 + 1791 * y^4 + 5223 * y^3 + 9633 * y^2 + 9768 * y + 3198)) : ℝ) := by positivity
    _ = gain (x+y+3) (x+y+4) (x+3) (x+y+3) (x+y+3) (x+4) := by
      unfold gain num den mass
      ring


set_option maxHeartbeats 0 in
/-- Exact polynomial certificate after the indicated nonnegative substitution. -/
theorem odd_up_gain (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < gain (x+3) (x+4) (x+y+4) (x+4) (x+4) (x+y+3) := by
  have hcert : 0 < ((3 * y * x^6 + (66 * y + 7) * x^5 + (6 * y^2 + 612 * y + 130) * x^4 + (90 * y^2 + 3069 * y + 992) * x^3 + (4 * y^3 + 510 * y^2 + 8816 * y + 3893) * x^2 + (28 * y^3 + 1296 * y^2 + 13838 * y + 7854) * x + (48 * y^3 + 1254 * y^2 + 9348 * y + 6504)) : ℝ) := by positivity
  calc
    0 < ((6*(x+2)*(x+4)^2)) * ((3 * y * x^6 + (66 * y + 7) * x^5 + (6 * y^2 + 612 * y + 130) * x^4 + (90 * y^2 + 3069 * y + 992) * x^3 + (4 * y^3 + 510 * y^2 + 8816 * y + 3893) * x^2 + (28 * y^3 + 1296 * y^2 + 13838 * y + 7854) * x + (48 * y^3 + 1254 * y^2 + 9348 * y + 6504)) : ℝ) := by positivity
    _ = gain (x+3) (x+4) (x+y+4) (x+4) (x+4) (x+y+3) := by
      unfold gain num den mass
      ring


end
end KiwiLean.S0007
