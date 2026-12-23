import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! An elementary critical-branching p-moment estimate. Separating one
summand keeps coefficient one in front of the diagonal p-moments. All
remaining terms are affine or involve products of *distinct* coordinates.
This avoids any assumption of a finite offspring second moment. -/
namespace KiwiLean.S0012
open Finset
open scoped Classical BigOperators
noncomputable section

theorem sublinear_affine_majorant {x K η : ℝ} (hx : 0 ≤ x) (hK : 0 < K)
    (hη : 0 ≤ η) (hη' : η ≤ 1) : x ^ η ≤ K ^ η * (1+x/K) := by
  have hy : 0 ≤ x/K := div_nonneg hx hK.le
  have hb : (x/K)^η ≤ 1+x/K := by
    rcases le_total (x/K) 1 with h|h
    · exact (Real.rpow_le_one hy h hη).trans (by linarith)
    · exact (Real.rpow_le_self_of_one_le h hη').trans (by linarith)
  have he : x=K*(x/K) := by field_simp
  calc
    x^η = (K*(x/K))^η := congrArg (fun z : ℝ => z^η) he
    _ = K^η*(x/K)^η := Real.mul_rpow hK.le hy
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hK.le _)

/-- The diagonal coefficient must be precisely 1 for the later branching
recursion to yield the geometric contraction m^{-η}. -/
theorem leave_one_out_power {ι : Type*} [DecidableEq ι] (A : Finset ι) (x : ι → ℝ)
    (hx : ∀ i∈A, 0 ≤ x i) {K η : ℝ} (hK : 0 < K) (hη : 0 ≤ η) (hη' : η ≤ 1) :
    (∑ i∈A, x i)^(1+η) ≤ (∑ i∈A, (x i)^(1+η)) +
      K^η * (∑ i∈A, x i*(1+(∑ j∈A.erase i,x j)/K)) := by
  have hs : 0 ≤ ∑ i∈A, x i := Finset.sum_nonneg hx
  rw [Real.rpow_add_of_nonneg hs (by norm_num) hη,Real.rpow_one,Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have ht : 0 ≤ ∑ j∈A.erase i,x j := Finset.sum_nonneg (fun j hj => hx j (Finset.mem_of_mem_erase hj))
  have he : (∑ j∈A,x j)=x i + ∑ j∈A.erase i,x j := (Finset.add_sum_erase A x hi).symm
  have hm := Real.rpow_add_le_add_rpow (hx i hi) ht hη hη'
  have hb := sublinear_affine_majorant ht hK hη hη'
  rw [Real.rpow_add_of_nonneg (hx i hi) (by norm_num) hη,Real.rpow_one,he]
  nlinarith [mul_le_mul_of_nonneg_left (hm.trans (add_le_add (le_refl ((x i)^η)) hb)) (hx i hi)]

/-- Uniform deterministic consequence of the exact one-step coefficient. -/
theorem power_uniform_of_rec {c C : ℝ} (hc : 0 ≤ c) (hc' : c<1)
    (a : ℕ → ℝ) (h : ∀ n, a (n+1) ≤ c*a n + C) :
    ∀ n, a n ≤ max (a 0) (C/(1-c)) := by
  intro n
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih =>
    have hb : C ≤ (1-c) * max (a 0) (C/(1-c)) := by
      have H := mul_le_mul_of_nonneg_left (le_max_right (a 0) (C/(1-c))) (sub_nonneg.mpr hc'.le)
      rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hc'.ne')] at H
      exact H
    exact (h n).trans (by nlinarith [mul_le_mul_of_nonneg_left ih hc])

#print axioms leave_one_out_power
#print axioms power_uniform_of_rec
end
end KiwiLean.S0012
