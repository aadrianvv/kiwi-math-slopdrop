import KiwiLean.R199.CrossingScales

/-!
# Algebraic estimates for the short triangular excess

A quadratic saving in the small-tau case is needed for stability.
In the large-tau case a fixed numerical saving suffices.
-/

namespace KiwiLean.R199.Crossing

open Finset Real
noncomputable section

def slope (q l : ℝ) := 9/5 - 10/3*(q-l)
def crest (q : ℝ) := q - q^2/2

theorem front_pos {q l : ℝ} (ln : 0 ≤ l) (qu : q ≤ 1) : 0 ≤ front q l :=
  add_nonneg (mul_nonneg ln (sub_nonneg.mpr qu)) (by positivity)

theorem slope_pos {q l : ℝ} (ln : 0 ≤ l) (qu : q ≤ 2/5) : 0 < slope q l := by
  unfold slope; linarith

theorem crest_pos {q : ℝ} (qn : 0 ≤ q) (qu : q ≤ 2) : 0 ≤ crest q := by
  unfold crest; nlinarith

theorem short_loss {q l : ℝ} (ln : 0 ≤ l) (lq : l ≤ q) (qu : q ≤ 2/5) :
    (front q l)^2/(2*slope q l) ≤ q^2/10 + l/30 := by
  have qn := ln.trans lq
  have x : crest q ≤ 0.32 := by unfold crest; nlinarith
  have f := front_pos ln (show q ≤ 1 by linarith)
  have wp := slope_pos ln qu
  have le : 9/5*front q l ≤ slope q l*crest q := by
    have hh : 0 ≤ (9/5)*(1-q)-10/3*crest q := by linarith
    have h := mul_nonneg (sub_nonneg.mpr lq) hh
    unfold front slope crest at *
    linarith only [h]
  have low : 0 ≤ 0.36*q^2 - q^2/2*crest q := by
    linarith [sq_nonneg q,mul_le_mul_of_nonneg_left x (sq_nonneg q)]
  have high : 0 ≤ 0.36*q^2+0.12*q-(crest q)^2 := by
    have p : 0 ≤ 0.12-0.64*q+0.9*q^2 := by linarith [sq_nonneg (q-16/45)]
    unfold crest
    linarith [mul_nonneg qn p,mul_nonneg (pow_nonneg qn 3) (sub_nonneg.mpr qu)]
  have product : front q l * crest q ≤ 0.36*q^2+0.12*l := by
    rcases qn.eq_or_lt with h|h
    · have eq := le_antisymm (lq.trans h.ge) ln
      rw [← h,eq]
      norm_num [front,crest]
    apply le_of_mul_le_mul_left _ h
    have hh := add_nonneg (mul_nonneg (sub_nonneg.mpr lq) low) (mul_nonneg ln high)
    unfold front crest at *
    linarith only [hh]
  apply (div_le_iff₀ (by positivity : 0 < 2*slope q l)).mpr
  linarith only [mul_le_mul_of_nonneg_left product wp.le,mul_le_mul_of_nonneg_left le f]

theorem large_loss {q : ℝ} (lo : 2*log 2-1 ≤ q) (hi : q ≤ 2) :
    1-(2*a-1)*exp (q/2) + (crest q)^2/(2*(9/5)) ≤ 0.769 := by
  have l : 0.386 ≤ q := by linarith [log_two_gt_d9]
  have n := exp_pos (q/2)
  have expLB : 1 + q/2 + q^2/8 ≤ exp (q/2) := by
    apply le_trans _ (sum_le_exp_of_nonneg (by linarith : 0 ≤ q/2) 3)
    norm_num [sum_range_succ,Nat.factorial]
    exact le_of_eq (by ring)
  have alg : 1-0.213*(1+q/2+q^2/8) + (crest q)^2/(2*(9/5)) ≤ 0.769 := by
    have p := sub_nonneg.mpr l
    unfold crest
    rw [show (q-q^2/2)^2/(2*(9/5)) = (5/18)*(q-q^2/2)^2 by ring]
    linarith only [p, sq_nonneg (q-0.386), pow_nonneg p 3,
      mul_nonneg (pow_nonneg p 3) (sub_nonneg.mpr hi)]
  linarith only [alg,expLB,mul_le_mul_of_nonneg_right a_tight.1.le n.le]

end
end KiwiLean.R199.Crossing
