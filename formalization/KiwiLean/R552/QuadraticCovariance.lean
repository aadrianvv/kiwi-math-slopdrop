import KiwiLean.R552.QuadraticEnergy
import KiwiLean.R552.QuadraticRowBound

/-! Finite covariance summation, before supplying the exact graph toggle moments. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552
open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] (G : SimpleGraph V)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem gibbsMean_weightedSquare (x : ℝ) (w : ι → ℝ)
    (F : ι → Finset (Sym2 V) → ℝ) :
    gibbsMean G x (fun M => (∑ i, w i * F i M)^2) =
      ∑ i, ∑ j, w i*w j * gibbsMean G x (fun M => F i M * F j M) := by
  calc
    _ = gibbsMean G x (fun M => ∑ i, ∑ j, w i*w j * (F i M * F j M)) := by
      apply gibbsMean_congr
      intro M
      rw [pow_two, sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by
      simp only [gibbsMean_sum, gibbsMean_const_mul]

theorem gibbsMean_weightedSquare_le (x : ℝ) (w : ι → ℝ) (a b K : ℝ)
    (hb : 0 ≤ b) (F : ι → Finset (Sym2 V) → ℝ)
    (adj : ι → ι → Prop) [DecidableRel adj]
    (hs : ∀ i j, adj i j ↔ adj j i)
    (hdeg : ∀ i, ((univ.filter (adj i)).card:ℝ) ≤ K)
    (hdiag : ∀ i, gibbsMean G x (fun M => F i M * F i M) ≤ a)
    (hlink : ∀ i j, i ≠ j → adj i j →
      |gibbsMean G x (fun M => F i M * F j M)| ≤ b)
    (hsep : ∀ i j, i ≠ j → ¬adj i j →
      gibbsMean G x (fun M => F i M * F j M) = 0) :
    gibbsMean G x (fun M => (∑ i, w i * F i M)^2) ≤ (a+b*K)*∑ i,w i^2 := by
  rw [gibbsMean_weightedSquare]
  have hsum : (∑ i, ∑ j, w i*w j * gibbsMean G x (fun M => F i M * F j M)) ≤
      ∑ i, ∑ j, ((if j=i then a*w i^2 else 0) +
        if adj i j then b*|w i*w j| else 0) := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    by_cases hij : i=j
    · subst j
      simp only [ite_true]
      have hp := mul_le_mul_of_nonneg_left (hdiag i) (mul_self_nonneg (w i))
      have hh : 0 ≤ (if adj i i then b*|w i*w i| else 0) := by
        split <;> positivity
      linarith
    · by_cases hadj : adj i j
      · simp only [Ne.symm hij,ite_false,hadj,ite_true,zero_add]
        have hh := le_abs_self (w i*w j * gibbsMean G x (fun M => F i M * F j M))
        rw [abs_mul] at hh
        exact hh.trans (by
          rw [mul_comm b]
          exact mul_le_mul_of_nonneg_left (hlink i j hij hadj) (abs_nonneg _))
      · simp [Ne.symm hij,hadj,hsep i j hij hadj]
  have hrow := weighted_link_sum_le adj hs w K hdeg
  have he : (∑ i, ∑ j, ((if j=i then a*w i^2 else 0) +
        if adj i j then b*|w i*w j| else 0)) =
      a*(∑ i, w i^2) + b*(∑ i, ∑ j ∈ univ.filter (adj i), |w i*w j|) := by
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    congr 1
    · rw [mul_sum]
    · simp only [mul_sum,sum_filter]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      split <;> simp_all
  rw [he] at hsum
  rw [add_mul,mul_assoc]
  exact hsum.trans (add_le_add_right (mul_le_mul_of_nonneg_left hrow hb) _)

#print axioms gibbsMean_weightedSquare_le

end KiwiLean.R552
