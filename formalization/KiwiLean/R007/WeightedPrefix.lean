import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
/-! An error bound at all prefixes of a physical block controls all
monotone test weights on it simultaneously, with exactly the *first*
weight, not the sum of all the weights. This gives the min(1,k/L)
factor for the Durfee cut test. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Finset
def prefixSum (x:ℕ→ℝ) (n:ℕ):ℝ:=∑i∈range n,x i
theorem prefix_upper (w x:ℕ→ℝ) (b:ℝ) (dec:∀i,w (i+1)≤w i) (n:ℕ)
    (H:∀j≤n,prefixSum x j≤b):
    (∑i∈range n,w i*x i)≤w 0*b-w n*(b-prefixSum x n):=by
  induction n with
  | zero=>simp [prefixSum]
  | succ n ih=>
    have A:=ih (fun j hj=>H j (hj.trans (Nat.le_succ n)))
    have T:=mul_le_mul_of_nonneg_right (dec n) (sub_nonneg.mpr (H (n+1) le_rfl))
    have R:prefixSum x (n+1)=prefixSum x n+x n:=sum_range_succ _ _
    rw [sum_range_succ,R] at ⊢
    rw [R] at T
    nlinarith only [A,T]

theorem weighted_prefix_bound (w x:ℕ→ℝ) (b:ℝ) (w0:∀i,0≤w i) (dec:∀i,w (i+1)≤w i)
    (n:ℕ) (H:∀j≤n,|prefixSum x j|≤b):
    |∑i∈range n,w i*x i|≤w 0*b:=by
  have P(j:ℕ) (h:j≤n):prefixSum x j≤b:=(le_abs_self _).trans (H j h)
  have Q(j:ℕ) (h:j≤n):-prefixSum x j≤b:=(neg_le_abs _).trans (H j h)
  have X(j:ℕ):prefixSum (fun i=>-x i) j= -prefixSum x j:=by simp [prefixSum]
  have A:=(prefix_upper w x b dec n P).trans (sub_le_self _ (mul_nonneg (w0 n) (sub_nonneg.mpr (P n le_rfl))))
  have E(j:ℕ) (h:j≤n):prefixSum (fun i=>-x i) j≤b:=(X j).trans_le (Q j h)
  have B:=(prefix_upper w (fun i=>-x i) b dec n E).trans (sub_le_self _ (mul_nonneg (w0 n) (sub_nonneg.mpr (E n le_rfl))))
  simp only [mul_neg,sum_neg_distrib] at B
  exact abs_le.mpr ⟨neg_le.mp B,A⟩

def rowWeight (k L i:ℕ):ℝ:=min 1 ((k:ℝ)/(L+i:ℕ))
theorem actual_durfee_weighted_error (k L n:ℕ) (lp:0<L) (x:ℕ→ℝ) (b:ℝ)
    (H:∀j≤n,|∑i∈range j,x i|≤b):
    |∑i∈range n,rowWeight k L i*x i|≤min 1 ((k:ℝ)/L)*b:=by
  have Z(i:ℕ):0≤rowWeight k L i:=le_min zero_le_one (by positivity)
  have D(i:ℕ):rowWeight k L (i+1)≤rowWeight k L i:=by
    apply min_le_min_left
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by exact_mod_cast (show 0<L+i by omega))
    exact_mod_cast (show L+i≤L+(i+1) by omega)
  simpa only [rowWeight,Nat.add_zero] using weighted_prefix_bound (rowWeight k L) x b Z D n H
#print axioms actual_durfee_weighted_error
end KiwiLean.R007.BlockApprox
