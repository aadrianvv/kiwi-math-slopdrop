import KiwiLean.R199.CrossingMoment
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# R199: sharp two-band estimate for the clipped first moment

Transport the mass from s ≤ a and from s > a separately, with upper
threshold a exp(tau/2) and lower threshold max(1/2, a exp(-tau/2)).
A bonus for mass below 1-a will be used in the small-tau regime.
-/

namespace KiwiLean.R199.Crossing

open Finset Real
noncomputable section

theorem a_lower : (606:ℝ)/1000 < a := by
  have he : exp (1/2) < 1000/606 := by
    have h : exp (1/2)^2 = exp 1 := by rw [sq,← exp_add]; norm_num
    nlinarith [exp_one_lt_d9,exp_pos (1/2)]
  rw [a,neg_div,exp_neg,lt_inv_comm₀ (by norm_num) (exp_pos _)]
  norm_num; linarith

theorem a_upper : a < 1 := Real.exp_lt_one_iff.mpr (by norm_num)

theorem clip_a_half : 1/2 < a := by linarith [a_lower]

theorem tau_nonneg (P : Finset ℕ) (y : ℝ) : 0 ≤ tau P y :=
  mul_nonneg (by norm_num) (mass_nonneg _)

theorem tau_le (P : Finset ℕ) (y : ℝ) : tau P y ≤ 2*mass P :=
  mul_le_mul_of_nonneg_left (mass_mono (filter_subset _ _)) (by norm_num)

theorem lam_nonneg (P : Finset ℕ) (y : ℝ) : 0 ≤ lam P y :=
  mul_nonneg (by norm_num) (mass_nonneg _)

private theorem exp_rise {t : ℝ} (ht : 0 ≤ t) :
    2 + t^2/4 ≤ exp (t/2) + exp (-(t/2)) := by
  have he := self_le_sinh_iff.mpr (show 0 ≤ t/4 by positivity)
  have hc := cosh_two_mul (t/4)
  rw [show 2*(t/4) = t/2 by ring,cosh_sq,cosh_eq] at hc
  nlinarith

theorem log_turn : log (a / (1/2)) = (2 * log 2 - 1)/2 := by
  rw [log_div (by linarith [a_lower]) (by norm_num),a,log_exp,one_div,log_inv]; ring

private theorem turn_tangent {t : ℝ} (ht : 2*log 2 - 1 ≤ t) :
    2*a + (t - (2*log 2 - 1))/2 ≤ exp (t/2) := by
  let d := (t-(2*log 2-1))/2
  have hd : 0 ≤ d := by unfold d; linarith
  have he : exp (t/2) = 2*a*exp d := by
    rw [show t/2 = log 2 + (-(1:ℝ)/2) + d by unfold d; ring,exp_add,exp_add,
      exp_log (by norm_num : (0:ℝ) < 2),a]
  rw [he]
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp d) (show 0 ≤ 2*a by linarith [a_lower])
  change 2*a+d ≤ _
  nlinarith [clip_a_half]

def clipped (P : Finset ℕ) (y : ℝ) :=
  ∑ p ∈ P, atom p * max (1/2) (coord y p)

private theorem upper_band {y e t : ℝ} (hy : 1 < y) (he : 0 ≤ e) (ht₀ : 0 ≤ t) (ht : t ≤ 2)
    {Q : Finset ℕ} (sub : Q ⊆ Nat.primesLE ⌊y⌋₊) (hm : 2*mass Q ≤ 1 - t + e) :
    clipped Q y ≤ 2*(1-a*exp (t/2)) + 32/log y + 4*e := by
  let v := a*exp (t/2)
  have vp : 0 < v := mul_pos (by linarith [a_lower]) (exp_pos _)
  have logv : log v = (t-1)/2 := by
    unfold v; rw [log_mul (by linarith [a_lower]) (exp_pos _).ne',a,log_exp,log_exp]; ring
  have vhalf : 1/2 ≤ v := clip_a_half.le.trans (le_mul_of_one_le_right
    (by linarith [a_lower]) (one_le_exp (by positivity)))
  by_cases hv : v ≤ 1
  · have h := transport hy vp hv (P := Q)
      (fun p hp => Nat.prime_of_mem_primesLE (sub hp))
      (fun p hp => (coord_le hy (Nat.prime_of_mem_primesLE (sub hp))).mp (coord_le_one hy (sub hp)))
    rw [one_div,log_inv,logv] at h
    have h' : clipped Q y ≤ ∑ p ∈ Q, atom p * max v (coord y p) := by
      exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
        (max_le_max vhalf le_rfl) (atom_nonneg p)
    change clipped Q y ≤ 2*(1-v)+32/log y+4*e
    linarith [mul_le_mul_of_nonneg_right hm vp.le,mul_le_mul_of_nonneg_right hv he]
  · have vh := not_le.mp hv
    have vl : v ≤ 3 := by
      calc
        v = exp ((t-1)/2) := by rw [← logv,exp_log vp]
        _ ≤ exp 1 := exp_le_exp.mpr (by linarith)
        _ ≤ 3 := exp_one_lt_three.le
    have th : 1 < t := by linarith [log_pos vh]
    have te : t-1 ≤ e := by linarith [mass_nonneg Q]
    have he' := add_one_le_exp (-(log v))
    rw [exp_neg,exp_log vp,logv,← one_div,le_div_iff₀ vp] at he'
    have one : clipped Q y ≤ 2*mass Q := by
      rw [← sum_atom]
      exact sum_le_sum fun p hp => mul_le_of_le_one_right (atom_nonneg p)
        (max_le (by norm_num) (coord_le_one hy (sub hp)))
    change clipped Q y ≤ 2*(1-v)+32/log y+4*e
    linarith [mul_le_mul_of_nonneg_right vl (sub_nonneg.mpr th.le),
      show 0 ≤ 32/log y from div_nonneg (by norm_num) (log_pos hy).le]

private theorem both_bands {y e u : ℝ} (hy : 1 < y) (he : 0 ≤ e) (hu : 1/2 ≤ u)
    (ua : u ≤ a) {P : Finset ℕ} (sub : P ⊆ Nat.primesLE ⌊y⌋₊)
    (hm : 2*mass P ≤ 2) (hm' : 2*mass P ≤ 1 + e) :
    clipped P y + (u-1/2)*lam P y ≤
      tau P y*u + 2*(a-u) - 2*u*log (a/u) + 2*(1-a*exp (tau P y/2)) + 64/log y + 4*e := by
  let R := initial P (scale y a)
  have rs : R ⊆ P := filter_subset _ _
  have pr (p : ℕ) (hp : p ∈ R) := Nat.prime_of_mem_primesLE (sub (rs hp))
  have inner := transport hy (show 0 < u by linarith) ua pr
    (fun p hp => (mem_filter.mp hp).2)
  have outer := upper_band hy he (tau_nonneg P y) ((tau_le P y).trans hm)
    (Q := P \ R) (sdiff_subset.trans sub) (by
      change 2*mass (P \ R) ≤ 1 - 2*mass R + e
      rw [mass,sum_sdiff_eq_sub rs,← mass,← mass]
      linarith)
  have split : clipped (P \ R) y + clipped R y = clipped P y :=
    sum_sdiff (f := fun p => atom p * max (1/2) (coord y p)) rs
  have eq : R.filter (fun p : ℕ => (p:ℝ) ≤ scale y (1-a)) = initial P (scale y (1-a)) := by
    ext p
    have le : scale y (1-a) ≤ scale y a := exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by linarith [clip_a_half]) (log_pos hy).le)
    simp only [R,initial,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans le⟩,h.2⟩⟩
  have adj : clipped R y + (u-1/2)*lam P y ≤ ∑ p ∈ R, atom p*max u (coord y p) := by
    rw [clipped,lam,I₁,← eq,← sum_atom,sum_filter,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    by_cases h : (p:ℝ) ≤ scale y (1-a)
    · have h' := (coord_le hy (pr p hp)).mpr h
      rw [ite_eq_left h,max_eq_left (by linarith [clip_a_half] : coord y p ≤ 1/2),
        max_eq_left (by linarith [clip_a_half] : coord y p ≤ u)]
      exact le_of_eq (by ring)
    · rw [ite_eq_right h,mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_left (max_le_max hu le_rfl) (atom_nonneg p)
  rw [show 2*mass R = tau P y from rfl] at inner
  simp only [div_eq_mul_inv] at outer inner ⊢
  linarith

theorem clip_small {y e : ℝ} (hy : 1 < y) (he : 0 ≤ e)
    {P : Finset ℕ} (sub : P ⊆ Nat.primesLE ⌊y⌋₊)
    (hm : 2*mass P ≤ 2) (hm' : 2*mass P ≤ 1 + e)
    (ht : tau P y ≤ 2*log 2 - 1) :
    clipped P y + (a*exp (-(tau P y/2))-1/2)*lam P y ≤
      2*(1-a) - a*(tau P y)^2/2 + 64/log y + 4*e := by
  let u := a*exp (-(tau P y/2))
  have ap : 0 < a := by linarith [clip_a_half]
  have up : 0 < u := mul_pos ap (exp_pos _)
  have heq : log (a/u) = tau P y/2 := by
    rw [log_div ap.ne' up.ne',show log u = _ from log_mul ap.ne' (exp_pos (-(tau P y/2))).ne',
      log_exp]; ring
  have uh : 1/2 ≤ u := by
    have h : log (a/u) ≤ log (a/(1/2)) := by rw [heq,log_turn]; linarith
    have h' := (log_le_log_iff (div_pos ap up) (div_pos ap (by norm_num))).mp h
    exact (div_le_div_iff_of_pos_left ap up (by norm_num)).mp h'
  have ua : u ≤ a := mul_le_of_le_one_right ap.le
    (exp_le_one_iff.mpr (by linarith [tau_nonneg P y]))
  have h := both_bands hy he uh ua sub hm hm'
  rw [heq] at h
  unfold u at h
  linarith [mul_le_mul_of_nonneg_left (exp_rise (tau_nonneg P y)) ap.le]

theorem clip_large {y e : ℝ} (hy : 1 < y) (he : 0 ≤ e)
    {P : Finset ℕ} (sub : P ⊆ Nat.primesLE ⌊y⌋₊)
    (hm : 2*mass P ≤ 2) (hm' : 2*mass P ≤ 1 + e)
    (ht : 2*log 2 - 1 ≤ tau P y) :
    clipped P y ≤ 1-(2*a-1)*exp (tau P y/2) + 64/log y + 4*e := by
  have h := both_bands hy he le_rfl clip_a_half.le sub hm hm'
  rw [log_turn] at h
  linarith [turn_tangent ht]

end
end KiwiLean.R199.Crossing
