import KiwiLean.R411.ChebyshevEndpoint
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! # A Lipschitz divided-difference bound by repeated Rolle

An interpolant of degree at most n+1 at n+2 distinct points has top
coefficient bounded by the Lipschitz constant of the nth derivative
divided by (n+1)!. This argument does not require the next derivative
to exist at every point.
-/

noncomputable section
namespace KiwiLean.R411.Nodes
open Polynomial Set

variable {a b : ℝ} {Y : ℝ → ℝ} {p : ℝ[X]} {n : ℕ}

def Agrees (Y : ℝ → ℝ) (p : ℝ[X]) (a b : ℝ) (m : ℕ) : Prop :=
  ∃ x : Fin m → ℝ, StrictMono x ∧ ∀ i, x i ∈ Icc a b ∧ Y (x i) = p.eval (x i)

theorem Agrees.step {m : ℕ} (h : Agrees Y p a b (m+1)) (diff : Differentiable ℝ Y) :
    Agrees (deriv Y) p.derivative a b m := by
  obtain ⟨x,mono,eq⟩ := h
  have pair (i : Fin m) : ∃ t ∈ Ioo (x i.castSucc) (x i.succ),
      deriv Y t - p.derivative.eval t = 0 := by
    have d (t : ℝ) := (diff t).hasDerivAt.sub (p.hasDerivAt t)
    apply exists_hasDerivAt_eq_zero (f := Y - fun t => p.eval t)
      (mono (by simp)) (fun t _ => (d t).continuousAt.continuousWithinAt) _
      (fun t _ => d t)
    simp only [Pi.sub_apply,(eq _).2,sub_self]
  choose y hy ey using pair
  refine ⟨y,?_,fun i => ⟨⟨(eq i.castSucc).1.1.trans (hy i).1.le,
    (hy i).2.le.trans (eq i.succ).1.2⟩,sub_eq_zero.mp (ey i)⟩⟩
  intro i j ij
  exact (hy i).2.trans_le ((mono.monotone (show i.succ ≤ j.castSucc from ij)).trans (hy j).1.le)

theorem Agrees.last (h : Agrees Y p a b (n+2)) (smooth : ContDiff ℝ n Y) :
    Agrees (iteratedDeriv n Y) (derivative^[n] p) a b 2 := by
  have go (k : ℕ) (hk : k ≤ n) :
      Agrees (iteratedDeriv k Y) (derivative^[k] p) a b (n-k+2) := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      have old := ih (by omega)
      rw [show n-k+2 = n-(k+1)+2+1 by omega] at old
      rw [iteratedDeriv_succ,Function.iterate_succ_apply']
      exact old.step (smooth.differentiable_iteratedDeriv k (by exact_mod_cast (show k < n by omega)))
  simpa using go n le_rfl

theorem Agrees.coefficient {M : ℝ} (h : Agrees Y p a b (n+2))
    (smooth : ContDiff ℝ n Y) (deg : p.natDegree ≤ n+1)
    (lip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |iteratedDeriv n Y x - iteratedDeriv n Y y| ≤ M * |x-y|) :
    (↑(n+1).factorial : ℝ) * |p.coeff (n+1)| ≤ M := by
  obtain ⟨x,mono,eq⟩ := h.last smooth
  have ne := (mono (show (0:Fin 2) < 1 by decide)).ne
  have bd := lip _ (eq 0).1 _ (eq 1).1
  have d : (derivative^[n] p).natDegree < 2 := (natDegree_iterate_derivative p n).trans_lt (by omega)
  have diff : (derivative^[n] p).eval (x 0) - (derivative^[n] p).eval (x 1) =
      ((n+1).factorial:ℝ) * p.coeff (n+1) * (x 0-x 1) := by
    have fac : (1+n).descFactorial n = (n+1).factorial := by
      rw [Nat.add_comm,Nat.descFactorial_eq_div (by omega)]
      simp
    rw [eval_eq_sum_range' d,eval_eq_sum_range' d]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,
      coeff_iterate_derivative,fac,nsmul_eq_mul]
    rw [Nat.add_comm 1 n]
    ring
  rw [(eq 0).2,(eq 1).2,diff,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at bd
  exact le_of_mul_le_mul_right bd (abs_pos.mpr (sub_ne_zero.mpr ne))

#print axioms Agrees.coefficient
end KiwiLean.R411.Nodes
