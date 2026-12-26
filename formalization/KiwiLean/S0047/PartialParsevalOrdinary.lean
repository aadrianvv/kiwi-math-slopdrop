import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Simultaneous source/target Parseval residual for ordinary correlation.
Source energy e_i and target norm weights w_i are nonnegative. Values on
unread classes need not be evaluated: global target energy and the minimum
unread weight give the uniform target bound K. -/
namespace KiwiLean.S0047
open Finset
open scoped BigOperators
noncomputable section

variable {ι : Type*} [DecidableEq ι]

theorem partial_parseval_ordinary (s A : Finset ι) (hA : A ⊆ s)
    (e w y : ι → ℝ) (N W K : ℝ) (hW : 0 < W) (hK : 0 ≤ K)
    (he : ∀ i ∈ s, 0 ≤ e i) (hw : ∀ i ∈ s, 0 ≤ w i)
    (source : ∑ i ∈ s, e i = N)
    (target : ∑ i ∈ s, w i*(y i)^2 ≤ N)
    (unread : ∀ i ∈ s \ A, W ≤ w i)
    (cap : N-(∑ i ∈ A, w i*(y i)^2) ≤ W*K^2) :
    ∑ i ∈ A, e i*y i - (N-∑ i ∈ A, e i)*K ≤ ∑ i ∈ s, e i*y i := by
  have tpart : (∑ i ∈ s \ A, w i*(y i)^2) + (∑ i ∈ A, w i*(y i)^2) =
      ∑ i ∈ s, w i*(y i)^2 := Finset.sum_sdiff hA
  have spart : (∑ i ∈ s \ A, e i) + (∑ i ∈ A, e i) = ∑ i ∈ s, e i := Finset.sum_sdiff hA
  have opart : (∑ i ∈ s \ A, e i*y i) + (∑ i ∈ A, e i*y i) = ∑ i ∈ s, e i*y i := Finset.sum_sdiff hA
  have bound : ∀ i ∈ s \ A, -K ≤ y i := by
    intro i hi
    have H : w i*(y i)^2 ≤ ∑ j ∈ s \ A, w j*(y j)^2 :=
      Finset.single_le_sum (fun j hj => mul_nonneg (hw j (Finset.mem_sdiff.mp hj).1) (sq_nonneg _)) hi
    have h1 : W*(y i)^2 ≤ w i*(y i)^2 := mul_le_mul_of_nonneg_right (unread i hi) (sq_nonneg _)
    have h2 : W*(y i)^2 ≤ W*K^2 := by linarith
    have h3 : (y i)^2 ≤ K^2 := le_of_mul_le_mul_left h2 hW
    by_contra hn
    have hy : y i < -K := lt_of_not_ge hn
    nlinarith [mul_pos (show 0 < -y i-K by linarith) (show 0 < -y i+K by linarith)]
  have hsum : ∑ i ∈ s \ A, -(e i*K) ≤ ∑ i ∈ s \ A, e i*y i := by
    apply Finset.sum_le_sum
    intro i hi
    have h := mul_le_mul_of_nonneg_left (bound i hi) (he i (Finset.mem_sdiff.mp hi).1)
    simpa [mul_neg] using h
  rw [Finset.sum_neg_distrib,←Finset.sum_mul] at hsum
  rw [source] at spart
  have mass : (∑ i ∈ s \ A, e i) = N-(∑ i ∈ A, e i) := by linarith
  rw [mass] at hsum
  linarith

#print axioms partial_parseval_ordinary
end
end KiwiLean.S0047
