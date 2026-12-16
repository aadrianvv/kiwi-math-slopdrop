import KiwiLean.R552.ReverseBernoulli

/-!
# An elementary Poisson upper bound on one tilted coefficient

Multiply the desired coefficient by its factorial. The one-factor
recurrence is then dominated by the first two binomial terms. The
argument is uniform even at a trial of probability one.
-/

set_option autoImplicit false
noncomputable section
open Polynomial
open scoped Nat
namespace KiwiLean.R552.Window

variable {s : Multiset ℝ} {a b p : ℝ}

private lemma first_two (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℕ) :
    a^(j+1) + (j+1:ℝ)*b*a^j ≤ (a+b)^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hh := mul_le_mul_of_nonneg_right ih (add_nonneg ha hb)
    push_cast
    rw [pow_succ (a+b) (j+1),pow_succ a (j+1),pow_succ a j]
    rw [pow_succ a j] at hh
    linarith only [hh,show 0 ≤ ((j:ℝ)+1)*b^2*a^j by positivity]

lemma trial_upper (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (1-p)*Real.exp p ≤ 1 ∧ p*Real.exp p ≤ p+2*p^2 := by
  constructor
  · have hh : 1-p ≤ Real.exp (-p) := by linarith only [Real.add_one_le_exp (-p)]
    refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  · have hh := convexOn_exp.2 (Set.mem_univ (1:ℝ)) (Set.mem_univ (0:ℝ))
      hp (sub_nonneg.mpr hp') (by ring)
    simp only [smul_eq_mul,mul_one,mul_zero,add_zero,Real.exp_zero] at hh
    have hu : Real.exp p ≤ 1+2*p := by
      linarith only [hh,mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le hp]
    linarith only [mul_le_mul_of_nonneg_left hu hp]

def mass (s : Multiset ℝ) : ℝ := center s + 2 * curvature s

lemma mass_nonneg (h : Valid s) : 0 ≤ mass s :=
  add_nonneg (center_nonneg h) (mul_nonneg (by norm_num) (curvature_nonneg s))

lemma mass_cons : mass (p ::ₘ s) = mass s + (p+2*p^2) := by
  rw [mass,center_cons,curvature_cons,mass]
  ring

theorem poisson_upper (h : Valid s) (j : ℕ) :
    (j ! : ℝ) * (law s).coeff j * Real.exp (center s) ≤ (mass s)^j := by
  induction s using Multiset.induction_on generalizing j with
  | empty =>
    cases j <;> simp [law,center,mass,curvature,coeff_one]
  | cons p s ih =>
    obtain ⟨hp,hp'⟩ := h.head
    obtain ⟨hf,hs⟩ := trial_upper hp hp'
    have hm := mass_nonneg h.tail
    have ha : 0 ≤ (1-p)*Real.exp p := mul_nonneg (sub_nonneg.mpr hp') (Real.exp_pos _).le
    have hb : 0 ≤ p*Real.exp p := mul_nonneg hp (Real.exp_pos _).le
    rw [center_cons,mass_cons,Real.exp_add,law_cons,trial,add_mul,mul_assoc (C p),
      mul_comm X,coeff_add,coeff_C_mul,coeff_C_mul]
    cases j with
    | zero =>
      have hh := mul_le_mul (ih h.tail 0) hf ha (pow_nonneg hm 0)
      rw [coeff_mul_X_zero,mul_zero,add_zero,pow_zero]
      rw [pow_zero,mul_one] at hh
      linarith only [hh]
    | succ j =>
      have hh := mul_le_mul (ih h.tail (j+1)) hf ha (pow_nonneg hm _)
      have ht := mul_le_mul_of_nonneg_left (mul_le_mul (ih h.tail j) hs hb
        (pow_nonneg hm _)) (show (0:ℝ) ≤ j+1 by positivity)
      rw [coeff_mul_X]
      rw [Nat.factorial_succ] at hh ⊢
      push_cast at hh ⊢
      linarith only [hh,ht,first_two hm (show 0 ≤ p+2*p^2 by positivity) j]

lemma law_coeff_le_one (h : Valid s) (j : ℕ) : (law s).coeff j ≤ 1 := by
  induction s using Multiset.induction_on generalizing j with
  | empty => cases j <;> simp [law,coeff_one]
  | cons p s ih =>
    rw [law_cons,trial,add_mul,mul_assoc (C p),mul_comm X,coeff_add,coeff_C_mul,coeff_C_mul]
    obtain ⟨hp,hp'⟩ := h.head
    have hg := mul_le_mul_of_nonneg_left (ih h.tail j) (sub_nonneg.mpr hp')
    cases j with
    | zero =>
      rw [coeff_mul_X_zero,mul_zero,add_zero]
      linarith only [hg,hp]
    | succ j =>
      rw [coeff_mul_X]
      linarith only [hg,mul_le_mul_of_nonneg_left (ih h.tail j) hp]

#print axioms poisson_upper
end KiwiLean.R552.Window
