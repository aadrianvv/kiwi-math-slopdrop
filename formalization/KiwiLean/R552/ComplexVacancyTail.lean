import KiwiLean.R552.ComplexVacancies
import Mathlib.Analysis.SpecificLimits.Basic

/-! Uniform geometric remainder on the closed half disk. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552

open Finset
open scoped BigOperators

theorem norm_taylor_tail_half {f : ℕ → ℂ} {s : ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hs : HasSum f s) (h : ∀ n, ‖f n‖ ≤ C*(1/2:ℝ)^n) (R : ℕ) :
    ‖s - ∑ n ∈ range (R+1), f n‖ ≤ 2*C*(1/2:ℝ)^(R+1) := by
  let k := R+1
  let g (n : ℕ) := f (n+k)
  let a := C*(1/2:ℝ)^k
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hsum : Summable (fun n : ℕ => a * (1/2:ℝ)^n) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left a
  have he (n : ℕ) : ‖g n‖ ≤ a*(1/2:ℝ)^n := by
    refine (h (n+k)).trans_eq ?_
    dsimp [a]
    rw [pow_add]
    ring
  have hn : Summable (fun n : ℕ => ‖g n‖) :=
    hsum.of_nonneg_of_le (fun _ => norm_nonneg _) he
  have H := hs.summable.sum_add_tsum_nat_add k
  rw [hs.tsum_eq] at H
  have htail : s - ∑ n ∈ range k, f n = ∑' n, g n := by
    change s - ∑ n ∈ range k, f n = ∑' n, f (n+k)
    exact sub_eq_iff_eq_add'.mpr H.symm
  have hv : (∑' n : ℕ, a * (1/2:ℝ)^n) = 2*C*(1/2:ℝ)^k := by
    rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
    dsimp [a]
    ring_nf
  change ‖s - ∑ n ∈ range k, f n‖ ≤ _
  rw [htail,←hv]
  exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum he hsum)

theorem vacancyLogCoeff_tail {P Q : Multiset ℝ} (hP : validRates P)
    (hQ : validRates Q) (hc : P.card = Q.card) {z : ℂ} (hz : ‖z‖ ≤ 1/2) (R : ℕ) :
    ‖(centeredRateLog Q z-centeredRateLog P z) -
       ∑ n ∈ range (R+1), (vacancyLogCoeff P Q n:ℂ)*z^n‖ ≤
      2*(sumVacancies P+sumVacancies Q)*(1/2:ℝ)^(R+1) := by
  have hC : 0 ≤ sumVacancies P+sumVacancies Q :=
    (abs_nonneg _).trans (vacancyLogCoeff_bound hP hQ hc 0)
  apply norm_taylor_tail_half hC (vacancyLogCoeff_hasSum hP hQ (lt_of_le_of_lt hz (by norm_num)))
  intro n
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow]
  exact mul_le_mul (vacancyLogCoeff_bound hP hQ hc n)
    (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) hC

#print axioms vacancyLogCoeff_tail
end KiwiLean.R552
