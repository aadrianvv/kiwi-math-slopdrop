import KiwiLean.R007.SignBallot

/-! # A ballot bound at the standard deviation scale

For fixed integer steps with random signs, the cubic x(A − 3V − x²)
is harmonic when V is the remaining sum of squares. A jump below zero
can only raise this potential upon killing. This yields a linear lower
bound in the initial height at scale √A, without a maximum-step loss.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open Finset

def energy {d : ℕ} (a : Fin d → ℤ) : ℝ := ∑ i, (a i:ℝ)^2

theorem energy_nonneg {d : ℕ} (a : Fin d → ℤ) : 0 ≤ energy a :=
  sum_nonneg (fun _ _ => sq_nonneg _)

open Classical in
def cappedPaths {d : ℕ} (A : ℝ) (a : Fin d → ℤ) (x : ℤ) : ℕ :=
  ∑ b : Fin d → Bool, if safe a x b ∧
    (x:ℝ) + ∑ i, (signStep (a i) (b i):ℝ) ≤ A then 1 else 0

theorem capped_le_paths {d : ℕ} (A : ℝ) (a : Fin d → ℤ) (x : ℤ) :
    cappedPaths A a x ≤ paths a x := by
  classical
  unfold cappedPaths paths
  apply sum_le_sum
  intro b _
  by_cases h : safe a x b <;> simp [h]
  split <;> omega

private theorem capped_rec {d : ℕ} (A : ℝ) (a : Fin (d+1) → ℤ) (x : ℤ) (hx : 0 ≤ x) :
    cappedPaths A a x = cappedPaths A (fun i => a i.succ) (x+a 0) +
      cappedPaths A (fun i => a i.succ) (x-a 0) := by
  classical
  unfold cappedPaths
  rw [← (splitBits d).symm.sum_comp (fun b => if safe a x b ∧
    (x:ℝ) + ∑ i, (signStep (a i) (b i):ℝ) ≤ A then (1:ℕ) else 0),
    Fintype.sum_prod_type,Fintype.sum_bool]
  have ht (z : ℤ) : signStep z true = z := rfl
  have hf (z : ℤ) : signStep z false = -z := rfl
  simp [splitBits,safe,hx,ht,hf,sub_eq_add_neg,Fin.sum_univ_succ,add_assoc]

private theorem ballot_aux {d : ℕ} (a : Fin d → ℤ) (x : ℤ) (h : 0 ≤ x)
    {A : ℝ} (ha : 0 ≤ A) (hv : 3 * energy a ≤ A^2) :
    (2:ℝ)^d * (x * (A^2 - 3 * energy a - x^2)) ≤ (cappedPaths A a x:ℝ) * A^3 := by
  induction d generalizing x with
  | zero =>
    have hx : 0 ≤ (x:ℝ) := by exact_mod_cast h
    rcases le_or_gt (x:ℝ) A with h'|h'
    · simp [cappedPaths,safe,h,h',energy]
      nlinarith only [mul_le_mul_of_nonneg_right h' (sq_nonneg A),pow_nonneg hx 3]
    · simp [cappedPaths,safe,h,not_le.mpr h',energy]
      exact mul_nonpos_of_nonneg_of_nonpos hx (sub_nonpos.mpr (pow_le_pow_left₀ ha h'.le 2))
  | succ d ih =>
    let t (i : Fin d) := a i.succ
    have e : energy a = (a 0:ℝ)^2 + energy t := Fin.sum_univ_succ _
    have ht : 3 * energy t ≤ A^2 := by linarith [sq_nonneg (a 0:ℝ)]
    have step (u : ℤ) (hu : -(abs (a 0)) ≤ u) :
        (2:ℝ)^d * (u * (A^2 - 3 * energy t - u^2)) ≤ (cappedPaths A t u:ℝ) * A^3 := by
      rcases le_or_gt 0 u with hz|hz
      · exact ih t u hz ht
      have hz' := capped_le_paths A t u
      rw [bad_start t u hz] at hz'
      rw [Nat.eq_zero_of_le_zero hz',Nat.cast_zero,zero_mul]
      have hu' : -(u:ℝ) ≤ |(a 0:ℝ)| := by exact_mod_cast (show -u ≤ |a 0| by omega)
      have hd : (u:ℝ) < 0 := by exact_mod_cast hz
      have hh := pow_le_pow_left₀ (neg_nonneg.mpr hd.le) hu' 2
      rw [neg_sq,sq_abs] at hh
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonpos_of_nonneg hd.le (by linarith [sq_nonneg (a 0:ℝ)]))
    have hp := step (x + a 0) (by linarith [neg_le_abs (a 0)])
    have hm := step (x - a 0) (by linarith [le_abs_self (a 0)])
    rw [capped_rec A a x h,Nat.cast_add,pow_succ,e]
    push_cast at hp hm
    change _ ≤ ((cappedPaths A t (x+a 0):ℝ) + (cappedPaths A t (x-a 0):ℝ)) * A^3
    linear_combination hp + hm

theorem capped_cubic_ballot {d : ℕ} (a : Fin d → ℤ) (x : ℕ) {A : ℝ} (ha : 0 ≤ A) :
    (2:ℝ)^d * ((x:ℝ) * (A^2 - 3 * energy a - (x:ℝ)^2)) ≤ (cappedPaths A a x:ℝ) * A^3 := by
  rcases le_or_gt (3 * energy a) (A^2) with hv | hv
  · simpa only [Int.cast_natCast] using ballot_aux a x (by omega) ha hv
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith [sq_nonneg (x:ℝ)]))).trans
    (by positivity)

theorem cubic_ballot {d : ℕ} (a : Fin d → ℤ) (x : ℕ) {A : ℝ} (ha : 0 ≤ A) :
    (2:ℝ)^d * ((x:ℝ) * (A^2 - 3 * energy a - (x:ℝ)^2)) ≤ (paths a x:ℝ) * A^3 :=
  (capped_cubic_ballot a x ha).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (capped_le_paths _ _ _)) (pow_nonneg ha _))

#print axioms capped_cubic_ballot
#print axioms cubic_ballot
end KiwiLean.R007.Switch
