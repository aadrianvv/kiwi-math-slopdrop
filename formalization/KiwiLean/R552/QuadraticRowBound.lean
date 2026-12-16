import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! The previous obstacle is purely local: a symmetric zero-diagonal
interaction matrix is controlled by its row cardinalities. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552
open Finset
open scoped BigOperators

theorem weighted_link_sum_le {ι : Type*} [Fintype ι]
    (adj : ι → ι → Prop) [DecidableRel adj]
    (hs : ∀ i j, adj i j ↔ adj j i) (w : ι → ℝ) (K : ℝ)
    (hdeg : ∀ i, (((univ.filter (adj i)).card:ℕ):ℝ) ≤ K) :
    (∑ i, ∑ j ∈ univ.filter (adj i), |w i * w j|) ≤ K * ∑ i, w i ^ 2 := by
  let R (i : ι) := univ.filter (adj i)
  change (∑ i, ∑ j ∈ R i, |w i * w j|) ≤ _
  have hself : ∀ i, (∑ j ∈ R i, w i^2) = ((R i).card:ℝ)*w i^2 := by
    intro i
    simp [nsmul_eq_mul]
  have hflip : (∑ i, ∑ j ∈ R i, w j^2) = ∑ i, ∑ j ∈ R i, w i^2 := by
    simp only [R, sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      by_cases h : adj i j
      · simp [h,(hs i j).mp h]
      · have hh : ¬ adj j i := fun hi => h ((hs i j).mpr hi)
        simp [h,hh]
  have hsum : (∑ i, ∑ j ∈ R i, |w i*w j|) ≤
      ∑ i, ∑ j ∈ R i, (w i^2+w j^2)/2 := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    rw [abs_mul]
    nlinarith [sq_nonneg (|w i|-|w j|), sq_abs (w i), sq_abs (w j)]
  have hh : (∑ i, ∑ j ∈ R i, (w i^2+w j^2)/2) =
      ∑ i, ((R i).card:ℝ)*w i^2 := by
    simp_rw [← sum_div]
    simp only [sum_add_distrib,hflip,hself]
    ring
  rw [hh] at hsum
  refine hsum.trans ?_
  rw [mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hdeg i) (sq_nonneg _)

#print axioms weighted_link_sum_le
end KiwiLean.R552
