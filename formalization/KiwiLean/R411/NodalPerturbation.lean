import KiwiLean.R411.NodalDouble

/-! # Chebyshev comparison functions

Subtract a strict contraction of a competitor from Tₙ + c Tₙ′. The top
available derivative is monotone independently of c. At a critical point
of Tₙ⁽ᵏ⁾ simplicity permits choosing c to match the next jet.
-/
noncomputable section
namespace KiwiLean.R411.Alternation
open Set Polynomial Polynomial.Chebyshev
open Spline (D D_eval sigma eval_iterated_deriv)

variable {n k : ℕ} {x a b c r : ℝ} {g : ℝ → ℝ}

theorem top (hn : 0 < n) (x : ℝ) : (derivative^[n] (T ℝ n)).eval x = sigma n := by
  have hd := natDegree_iterate_derivative (T ℝ n) n
  rw [natDegree_T,Int.natAbs_natCast,Nat.sub_self] at hd
  rw [← D_self_sigma hn,← D_eval hn le_rfl,eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)]
  simp

theorem simple (hk : k < n) (hx : x ∈ Icc (-1:ℝ) 1)
    (hz : (derivative^[k] (T ℝ n)).eval x = 0) :
    (derivative^[k+1] (T ℝ n)).eval x ≠ 0 := by
  have hn : 0 < n := by omega
  have hp : (derivative^[k] (T ℝ n)).eval 1 ≠ 0 := by
    rw [D_eval hn hk.le]
    unfold D
    positivity
  have ha : -1 < x := by
    refine lt_of_le_of_ne hx.1 ?_
    intro h
    rw [← h] at hz
    exact hp (by simpa using Central.derivative_root_symmetry n k (-1) hz)
  have hb : x < 1 := lt_of_le_of_ne hx.2 (fun h => hp (by rwa [h] at hz))
  have hs : 1-x^2 ≠ 0 := by nlinarith
  intro hz'
  have he (j : ℕ) (hj : k ≤ j) :
      (derivative^[j] (T ℝ n)).eval x = 0 ∧ (derivative^[j+1] (T ℝ n)).eval x = 0 := by
    induction j, hj using Nat.le_induction with
    | base => exact ⟨hz,hz'⟩
    | succ j _ ih =>
      refine ⟨ih.2,?_⟩
      have hh := one_sub_X_sq_mul_iterate_derivative_T_eval (R := ℝ) n j x
      rw [ih.1,ih.2,mul_zero,mul_zero,sub_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left hs
  have hh := (he n hk.le).1
  rw [top hn] at hh
  exact (by unfold sigma; positivity : 0 < sigma n).ne' hh

theorem smooth_eval (p : ℝ[X]) (m : ℕ) : ContDiff ℝ m (fun x => p.eval x) := by
  rw [contDiff_nat_iff_iteratedDeriv]
  constructor
  · intro j _
    rw [eval_iterated_deriv]
    exact continuous_iff_continuousAt.mpr fun x => ((derivative^[j] p).hasDerivAt x).continuousAt
  · intro j _
    rw [eval_iterated_deriv]
    exact fun x => ((derivative^[j] p).hasDerivAt x).differentiableAt

def perturb (n : ℕ) (g : ℝ → ℝ) (r c : ℝ) :=
  ((fun x => (T ℝ n).eval x) + (fun x => c * (derivative (T ℝ n)).eval x)) -
    (fun x => r * g x)

theorem smooth_perturb (hg : IntervalAdmissible n (-1) 1 g) (r c : ℝ) :
    ContDiff ℝ (n-1:ℕ) (perturb n g r c) :=
  ((smooth_eval _ _).add (contDiff_const.mul (smooth_eval _ _))).sub (contDiff_const.mul hg.1)

theorem jet (hg : IntervalAdmissible n (-1) 1 g) (hk : k < n) (r c x : ℝ) :
    iteratedDeriv k (perturb n g r c) x = (derivative^[k] (T ℝ n)).eval x +
      c * (derivative^[k+1] (T ℝ n)).eval x - r * iteratedDeriv k g x := by
  have hg' : ContDiff ℝ k g := hg.1.of_le (by exact_mod_cast (show k ≤ n-1 by omega))
  have h₁ := smooth_eval (T ℝ n) k
  have h₂ : ContDiff ℝ k (fun x => c * (derivative (T ℝ n)).eval x) :=
    contDiff_const.mul (smooth_eval _ _)
  have h₃ : ContDiff ℝ k (fun x => r * g x) := contDiff_const.mul hg'
  have h₄ : ContDiff ℝ k ((fun x => (T ℝ n).eval x) + (fun x => c * (derivative (T ℝ n)).eval x)) := h₁.add h₂
  rw [perturb,iteratedDeriv_sub h₄.contDiffAt h₃.contDiffAt,
    iteratedDeriv_add h₁.contDiffAt h₂.contDiffAt,iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field,eval_iterated_deriv,eval_iterated_deriv,
    Function.iterate_succ_apply]

theorem top_slope (hn : 0 < n) (hab : a < b) :
    (derivative^[n-1] (T ℝ n)).eval b - (derivative^[n-1] (T ℝ n)).eval a = sigma n*(b-a) := by
  let p := derivative^[n-1] (T ℝ n)
  have hd (t : ℝ) : HasDerivAt (fun x => p.eval x) (sigma n) t := by
    have hh := p.hasDerivAt t
    unfold p at hh ⊢
    rw [← Function.iterate_succ_apply' (derivative (R := ℝ)) (n-1),show (n-1).succ = n by omega,
      top hn] at hh
    exact hh
  obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope (fun x => p.eval x) (fun _ => sigma n)
    hab (continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)).continuousOn
    (fun x _ => hd x)
  exact ((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he).symm

theorem monotone_top (hn : 0 < n) (hg : IntervalAdmissible n (-1) 1 g) (hr : |r| < 1)
    (c : ℝ) : MonotoneOn (iteratedDeriv (n-1) (perturb n g r c)) (Icc (-1) 1) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with he|h
  · exact he ▸ le_rfl
  have hh := hg.2.2 b hb a ha
  rw [abs_of_pos (sub_pos.mpr h)] at hh
  have he := le_trans (le_abs_self (r * (iteratedDeriv (n-1) g b - iteratedDeriv (n-1) g a)))
    ((abs_mul _ _).le.trans ((mul_le_of_le_one_left (abs_nonneg _) hr.le).trans hh))
  rw [jet hg (by omega) r c a,jet hg (by omega) r c b,Nat.sub_add_cancel hn,top hn,top hn]
  linarith only [top_slope hn h,he]

#print axioms monotone_top
#print axioms simple
end KiwiLean.R411.Alternation
