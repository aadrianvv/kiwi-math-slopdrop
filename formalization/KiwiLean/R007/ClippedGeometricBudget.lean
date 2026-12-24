import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic
/-! A decaying endpoint wall of height D moves only O(1+log(1+D)) whole
blocks at full cost. The remaining displacement is uniformly bounded,
with an explicit geometric tail for every finite length. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Real Finset

theorem clipped_geometric_tail {D q : ℝ} (hD : 0≤D) (hq : 0≤q) (h1 : q<1) (k n : ℕ) :
    ∑ i ∈ Ico k n, min (D*q^i) 1 ≤ D*q^k/(1-q) := by
  calc
    _ ≤ ∑ i ∈ Ico k n, D*q^i := Finset.sum_le_sum (fun i _ => min_le_left _ _)
    _ = D*(∑ i ∈ Ico k n, q^i) := (Finset.mul_sum ..).symm
    _ ≤ D*(q^k/(1-q)) := mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hq h1) hD
    _ = _ := by ring

theorem clipped_geometric_budget {D q : ℝ} (hD : 0≤D) (hq : 0≤q) (h1 : q<1) (k n : ℕ)
    (hk : D*q^k≤1) : ∑ i ∈ range n, min (D*q^i) 1 ≤ (k:ℝ)+1/(1-q) := by
  have head (r : ℕ) : ∑ i ∈ range r, min (D*q^i) 1 ≤ (r:ℝ) := by
    exact (Finset.sum_le_sum (s:=range r) (fun i _ => min_le_right (D*q^i) 1)).trans_eq (by simp)
  by_cases h : k≤n
  · rw [← sum_range_add_sum_Ico (fun i => min (D*q^i) 1) h]
    exact add_le_add (head k) ((clipped_geometric_tail hD hq h1 k n).trans
      (div_le_div_of_nonneg_right hk (sub_nonneg.mpr h1.le)))
  · exact (head n).trans ((Nat.cast_le.mpr (le_of_not_ge h)).trans
      (le_add_of_nonneg_right (div_nonneg zero_le_one (sub_nonneg.mpr h1.le))))

theorem clipped_exponential_budget {D η : ℝ} (hD : 0≤D) (hη : 0<η) (n : ℕ) :
    ∑ i ∈ range n, min (D*(exp (-η))^i) 1 ≤ log (1+D)/η + 1 + 1/(1-exp (-η)) := by
  let k := ⌈log (1+D)/η⌉₊
  have d : 0<1+D := by positivity
  have A : log (1+D) / η ≤ (k:ℝ) := Nat.le_ceil _
  have B : log (1+D) ≤ (k:ℝ)*η := (div_le_iff₀ hη).mp A
  have C : (k:ℝ) ≤ log (1+D)/η + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg (log_nonneg (by linarith)) hη.le)).le
  have eq : exp (-η)^k = exp (-((k:ℝ)*η)) := by rw [← exp_nat_mul];congr 1;ring
  have hk : D*(exp (-η))^k ≤ 1 := by
    rw [eq]
    calc
      _ ≤ (1+D)*exp (-log (1+D)) := mul_le_mul (by linarith) (exp_le_exp.mpr (neg_le_neg B)) (exp_pos _).le d.le
      _ = 1 := by rw [exp_neg,exp_log d,mul_inv_cancel₀ d.ne']
  exact (clipped_geometric_budget hD (exp_pos _).le (exp_lt_one_iff.mpr (neg_lt_zero.mpr hη)) k n hk).trans
    (add_le_add_right C _)
#print axioms clipped_geometric_tail
#print axioms clipped_exponential_budget
end KiwiLean.R007.Gaussian
