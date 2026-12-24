module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fixed-count Goldberg §5: exact no-critical residue reduction

The zero and the two simple 1-points supply the three exact residue
equalities for exp L. Normalizing the chord gives the real algebra
in (176), the tanh relation, the correctly branched logarithm,
and the scaled divided difference G(−iu). The later quantitative
positivity of Re G and geometric stationarity are separate.
-/

namespace KiwiLean.R400.FixedUnivalentResidues

open Complex
noncomputable section

structure Residues (L : ℂ → ℂ) (a b c : ℂ) : Prop where
  atZero : Complex.exp (L a) = -((a-b)*(a-c))
  atFirstOne : Complex.exp (L b) = (b-a)*(b-c)
  atSecondOne : Complex.exp (L c) = (c-a)*(c-b)

def halfChord (b c : ℂ) : ℂ := (b-c)/2
def midpoint (b c : ℂ) : ℂ := (b+c)/2
def chordPosition (a b c : ℂ) : ℂ := (a-midpoint b c)/halfChord b c
def halfLogDifference (L : ℂ → ℂ) (b c : ℂ) : ℂ := (L b-L c)/2
def meanLogDifference (L : ℂ → ℂ) (a b c : ℂ) : ℂ := L a-(L b+L c)/2

def secondDividedDifference (L : ℂ → ℂ) (a b c : ℂ) : ℂ :=
  (((L a-L c)/(a-c)) - ((L b-L c)/(b-c)))/(a-b)

def comparisonG (z : ℂ) : ℂ :=
  (Complex.cos z)^2 * Complex.log (2*Complex.cos z) + z*Complex.sin z*Complex.cos z

theorem residues_distinct {L : ℂ → ℂ} {a b c : ℂ} (data : Residues L a b c) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  constructor
  · intro e
    exact Complex.exp_ne_zero (L a) (by rw [data.atZero, e, sub_self, zero_mul, neg_zero])
  · constructor
    · intro e
      exact Complex.exp_ne_zero (L a) (by rw [data.atZero, e, sub_self, mul_zero, neg_zero])
    · intro e
      exact Complex.exp_ne_zero (L b) (by rw [data.atFirstOne, e, sub_self, mul_zero])

private theorem chord_coordinates {a b c : ℂ} (bc : b ≠ c) :
    let h := halfChord b c
    let t := chordPosition a b c
    h ≠ 0 ∧ a-b = h*(t-1) ∧ a-c = h*(t+1) ∧ b-c = 2*h := by
  dsimp only
  have hNZ : halfChord b c ≠ 0 := div_ne_zero (sub_ne_zero.mpr bc) (by norm_num)
  have cancel : halfChord b c * chordPosition a b c = a-midpoint b c := by
    rw [chordPosition, mul_comm, div_mul_cancel₀ _ hNZ]
  have al : a-b = halfChord b c * (chordPosition a b c-1) := by
    rw [mul_sub, cancel, mul_one, midpoint, halfChord]
    ring
  have ar : a-c = halfChord b c * (chordPosition a b c+1) := by
    rw [mul_add, cancel, mul_one, midpoint, halfChord]
    ring
  exact ⟨hNZ, al, ar, by rw [halfChord]; ring⟩

/-- The literal three numerator formulas in the normalized chord. -/
theorem normalized_residues {L : ℂ → ℂ} {a b c : ℂ} (data : Residues L a b c) :
    let h := halfChord b c
    let t := chordPosition a b c
    Complex.exp (L a) = h^2*(1-t^2) ∧ Complex.exp (L b) = 2*h^2*(1-t) ∧
      Complex.exp (L c) = 2*h^2*(1+t) := by
  obtain ⟨_, _, bc⟩ := residues_distinct data
  obtain ⟨_, al, ar, across⟩ := chord_coordinates (a := a) bc
  dsimp only
  have ba : b-a = -(a-b) := by ring
  have ca : c-a = -(a-c) := by ring
  have cb : c-b = -(b-c) := by ring
  exact ⟨by rw [data.atZero, al, ar]; ring, by rw [data.atFirstOne, ba, al, across]; ring,
    by rw [data.atSecondOne, ca, cb, ar, across]; ring⟩

private theorem pos_re_cosh {u : ℂ} (small : ‖u‖ ≤ 13/10) : 0 < (Complex.cosh u).re := by
  have re : (Complex.cosh u).re = Real.cosh u.re * Real.cos u.im := by
    rw [Complex.cosh, Complex.div_ofNat_re, Complex.add_re, Complex.exp_re, Complex.exp_re,
      Complex.neg_re, Complex.neg_im, Real.cos_neg, Real.cosh_eq]
    ring
  have im := (Complex.abs_im_le_norm u).trans small
  have a : |u.im| < Real.pi/2 := by linarith [Real.pi_gt_three]
  rw [re]
  exact mul_pos (Real.cosh_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp a))

private theorem tanh_relation_from_ratio {t u : ℂ} (coshNZ : Complex.cosh u ≠ 0)
    (ratio : Complex.exp (2*u)*(1+t) = 1-t) : t = -Complex.tanh u := by
  have cancel : Complex.exp (-u)*Complex.exp (2*u) = Complex.exp u := by
    rw [← Complex.exp_add, show -u+2*u=u by ring]
  have e := congrArg (fun z : ℂ => Complex.exp (-u)*z) ratio
  change Complex.exp (-u)*(Complex.exp (2*u)*(1+t)) = Complex.exp (-u)*(1-t) at e
  rw [← mul_assoc, cancel] at e
  rw [Complex.tanh_eq_sinh_div_cosh, ← neg_div]
  apply (eq_div_iff coshNZ).2
  rw [Complex.cosh, Complex.sinh]
  linear_combination (1/2:ℂ)*e

/-- Both identities on FIXED-COUNTS.md §5 lines 178–182. The
explicit smallness bounds are what avoid an ambiguity modulo 2πi. -/
theorem tanh_and_log_reduction {L : ℂ → ℂ} {a b c : ℂ} (res : Residues L a b c)
    (smallHalf : ‖halfLogDifference L b c‖ ≤ 13/10)
    (smallMean : ‖meanLogDifference L a b c‖ ≤ 13/5) :
    let t := chordPosition a b c
    let u := halfLogDifference L b c
    t = -Complex.tanh u ∧ meanLogDifference L a b c = -Complex.log (2*Complex.cosh u) := by
  let h := halfChord b c
  let t := chordPosition a b c
  let u := halfLogDifference L b c
  let v := meanLogDifference L a b c
  obtain ⟨_, _, bc⟩ := residues_distinct res
  have hNZ : h ≠ 0 := div_ne_zero (sub_ne_zero.mpr bc) (by norm_num)
  obtain ⟨ea, eb, ec⟩ := normalized_residues res
  change Complex.exp (L a) = h^2*(1-t^2) at ea
  change Complex.exp (L b) = 2*h^2*(1-t) at eb
  change Complex.exp (L c) = 2*h^2*(1+t) at ec
  have tp : 1+t ≠ 0 := by
    intro zero
    rw [zero, mul_zero] at ec
    exact Complex.exp_ne_zero _ ec
  have tm : 1-t ≠ 0 := by
    intro zero
    rw [zero, mul_zero] at eb
    exact Complex.exp_ne_zero _ eb
  have expTwo : Complex.exp (2*u) = Complex.exp (L b) / Complex.exp (L c) := by
    rw [show 2*u=L b-L c by dsimp [u, halfLogDifference]; ring, Complex.exp_sub]
  have ratio : Complex.exp (2*u)*(1+t) = 1-t := by
    rw [expTwo, eb, ec]
    field_simp [hNZ, tp]
  have chPos : 0 < (Complex.cosh u).re := pos_re_cosh smallHalf
  have chNZ : Complex.cosh u ≠ 0 := by
    intro e
    simp [e] at chPos
  have tEq : t = -Complex.tanh u := tanh_relation_from_ratio chNZ ratio
  have ev : Complex.exp v = Complex.exp u * (1+t)/2 := by
    rw [show v = u+(L a-L b) by dsimp [v, u, meanLogDifference, halfLogDifference]; ring,
      Complex.exp_add, Complex.exp_sub, ea, eb]
    field_simp [hNZ, tm]
    ring
  have recip : Complex.exp v = 1/(2*Complex.cosh u) := by
    rw [ev, tEq, Complex.tanh_eq_sinh_div_cosh]
    calc
      _ = Complex.exp u*(Complex.cosh u-Complex.sinh u)/(2*Complex.cosh u) := by
        field_simp [chNZ]
        ring
      _ = _ := by rw [Complex.cosh_sub_sinh, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have vIm : |v.im| ≤ 13/5 := (Complex.abs_im_le_norm v).trans smallMean
  have vRange : -Real.pi < v.im ∧ v.im ≤ Real.pi := by
    obtain ⟨lo, hi⟩ := abs_le.mp vIm
    constructor <;> linarith [Real.pi_gt_three]
  have twoRe : 0 < (2*Complex.cosh u).re := by
    rw [Complex.mul_re]
    simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    positivity
  have twoArg : (2*Complex.cosh u).arg ≠ Real.pi := by
    have small := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl twoRe)
    intro eq
    rw [eq, abs_of_pos Real.pi_pos] at small
    linarith [Real.pi_pos]
  refine ⟨tEq, ?_⟩
  change v = -Complex.log (2*Complex.cosh u)
  rw [← Complex.log_exp vRange.1 vRange.2, recip, one_div, Complex.log_inv _ twoArg]

private theorem divided_difference_chord {L : ℂ → ℂ} {a b c : ℂ}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (halfChord b c)^2 * secondDividedDifference L a b c =
      (meanLogDifference L a b c - chordPosition a b c * halfLogDifference L b c) /
        ((chordPosition a b c)^2 - 1) := by
  let h := halfChord b c
  let t := chordPosition a b c
  obtain ⟨hNZ, al, ar, across⟩ := chord_coordinates (a := a) bc
  have hh : h ≠ 0 := hNZ
  have tm : t-1 ≠ 0 := by
    intro zero
    rw [zero, mul_zero] at al
    exact ab (sub_eq_zero.mp al)
  have tp : t+1 ≠ 0 := by
    intro zero
    rw [zero, mul_zero] at ar
    exact ac (sub_eq_zero.mp ar)
  rw [secondDividedDifference, ar, across, al]
  change h^2 * (((L a-L c)/(h*(t+1)) - ((L b-L c)/(2*h)))/(h*(t-1))) =
    (meanLogDifference L a b c - t * halfLogDifference L b c) / (t^2-1)
  rw [show t^2-1=(t-1)*(t+1) by ring, meanLogDifference, halfLogDifference]
  field_simp [hh, tm, tp]
  ring

/-- The scaled divided difference in §5 is exactly G(−iu); this
does not assume any bound or positivity for G. -/
theorem normalized_divided_difference_eq_G {L : ℂ → ℂ} {a b c : ℂ} (res : Residues L a b c)
    (smallHalf : ‖halfLogDifference L b c‖ ≤ 13/10)
    (smallMean : ‖meanLogDifference L a b c‖ ≤ 13/5) :
    (halfChord b c)^2 * secondDividedDifference L a b c =
      comparisonG (-(halfLogDifference L b c)*I) := by
  obtain ⟨ab, ac, bc⟩ := residues_distinct res
  obtain ⟨ht, hv⟩ := tanh_and_log_reduction res smallHalf smallMean
  let u := halfLogDifference L b c
  change chordPosition a b c = -Complex.tanh u at ht
  change meanLogDifference L a b c = -Complex.log (2*Complex.cosh u) at hv
  have cp : 0 < (Complex.cosh u).re := pos_re_cosh smallHalf
  have cn : Complex.cosh u ≠ 0 := by intro eq; simp [eq] at cp
  have denom : (-Complex.tanh u)^2-1 = -1/(Complex.cosh u)^2 := by
    rw [Complex.tanh_eq_sinh_div_cosh]
    field_simp [cn]
    linear_combination -(Complex.cosh_sq_sub_sinh_sq (x := u))
  have sine : Complex.sin (-u*I) = -Complex.sinh u * I := by
    rw [Complex.sin_mul_I, Complex.sinh_neg]
  have product : (-u*I)*(-Complex.sinh u*I) = -u*Complex.sinh u := by
    rw [show (-u*I)*(-Complex.sinh u*I) = u*Complex.sinh u*(I*I) by ring, I_mul_I]
    ring
  rw [divided_difference_chord ab ac bc, ht, hv]
  change (-Complex.log (2*Complex.cosh u) - (-Complex.tanh u)*u) /
      ((-Complex.tanh u)^2-1) = comparisonG (-u*I)
  rw [denom, Complex.tanh_eq_sinh_div_cosh, comparisonG, Complex.cos_mul_I, Complex.cosh_neg, sine, product]
  field_simp [cn]
  ring

/-- In §5 the (6) chord Lipschitz bound gives precisely the two
principal-strip estimates, using only that all three marks have
modulus at most one. No acute-triangle assumption is needed here. -/
theorem small_logs_of_case6_on_marks {L : ℂ → ℂ} {a b c : ℂ}
    (aUnit : ‖a‖ ≤ 1) (bUnit : ‖b‖ ≤ 1) (cUnit : ‖c‖ ≤ 1)
    (ab : ‖L a-L b‖ ≤ (13/10)*‖a-b‖) (ac : ‖L a-L c‖ ≤ (13/10)*‖a-c‖)
    (bc : ‖L b-L c‖ ≤ (13/10)*‖b-c‖) :
    ‖halfLogDifference L b c‖ ≤ 13/10 ∧ ‖meanLogDifference L a b c‖ ≤ 13/5 := by
  have diam {x y : ℂ} (xu : ‖x‖ ≤ 1) (yu : ‖y‖ ≤ 1) : ‖x-y‖ ≤ 2 :=
    (norm_sub_le x y).trans (by linarith)
  have aB := diam aUnit bUnit
  have aC := diam aUnit cUnit
  have bC := diam bUnit cUnit
  constructor
  · rw [halfLogDifference, norm_div]
    norm_num
    linarith
  · rw [show meanLogDifference L a b c = ((L a-L b)+(L a-L c))/2 by
      unfold meanLogDifference; ring, norm_div]
    have tri := norm_add_le (L a-L b) (L a-L c)
    norm_num
    linarith

/-- Fully exact no-critical algebraic benchmark, with only actual
residues, unit marks, and (6) pairwise bounds. -/
theorem normalized_divided_difference_eq_G_of_case6 {L : ℂ → ℂ} {a b c : ℂ}
    (res : Residues L a b c)
    (aUnit : ‖a‖ ≤ 1) (bUnit : ‖b‖ ≤ 1) (cUnit : ‖c‖ ≤ 1)
    (ab : ‖L a-L b‖ ≤ (13/10)*‖a-b‖) (ac : ‖L a-L c‖ ≤ (13/10)*‖a-c‖)
    (bc : ‖L b-L c‖ ≤ (13/10)*‖b-c‖) :
    (halfChord b c)^2 * secondDividedDifference L a b c =
      comparisonG (-(halfLogDifference L b c)*I) := by
  obtain ⟨half, mean⟩ := small_logs_of_case6_on_marks aUnit bUnit cUnit ab ac bc
  exact normalized_divided_difference_eq_G res half mean

end
end KiwiLean.R400.FixedUnivalentResidues
