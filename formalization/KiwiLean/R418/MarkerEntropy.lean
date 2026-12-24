import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! R418 §4: explicit control of the unlabelled marker count with exactly
the exponential constant of Lemma 1. No Stirling input is needed for the
upper bound used by the manuscript. -/
namespace KiwiLean.R418

open Finset Filter
open scoped Topology

/-- Cost per replica of placing one marker among n data entries. -/
noncomputable def markerEntropy (n : ℕ) : ℝ := ((n:ℝ)+1)^(n+1)/(n:ℝ)^n

/-- A single term of the nonnegative binomial expansion. -/
private lemma binomial_weight_le (x : ℝ) (hx : 0 ≤ x) (N m : ℕ) (hm : m ≤ N) :
    x^(N-m) * N.choose m ≤ (1+x)^N := by
  rw [add_pow]
  simpa only [one_pow,one_mul] using
    (Finset.single_le_sum (f := fun i : ℕ => (1:ℝ)^i * x^(N-i) * N.choose i)
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))

/-- At sizes N=k(n+1)+b+1, the number of ways to select the k+1 markers is
at most C(n,b) times the k-th power of the exact manuscript entropy constant.
The prefactor is independent of k. -/
theorem marker_count_bound {n : ℕ} (hn : 0 < n) (k b : ℕ) :
    (((k*(n+1)+b+1).choose (k+1) : ℕ) : ℝ) ≤
      (((n:ℝ)+1)^(b+1)/(n:ℝ)^b) * markerEntropy n ^ k := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  let N := k*(n+1)+b+1
  have hm : k+1 ≤ N := by dsimp [N]; rw [Nat.mul_add,Nat.mul_one]; omega
  have e : N-(k+1) = n*k+b := by
    dsimp [N]; rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm k n]; omega
  have eN : N = (n+1)*k+(b+1) := by dsimp [N]; ring
  have h := binomial_weight_le (n:ℝ) hnR.le N (k+1) hm
  rw [e, pow_add, pow_mul,add_comm (1:ℝ) n] at h
  have H : ((n:ℝ)^n)^k * (n:ℝ)^b * N.choose (k+1) ≤
      (((n:ℝ)+1)^(n+1))^k * ((n:ℝ)+1)^(b+1) := by
    calc
      _ = ((n:ℝ)^n)^k * (n:ℝ)^b * N.choose (k+1) := by rfl
      _ ≤ ((n:ℝ)+1)^N := h
      _ = _ := by rw [eN,pow_add,pow_mul]
  change ((N.choose (k+1):ℕ):ℝ) ≤ _
  rw [markerEntropy, div_pow,div_mul_div_comm,le_div_iff₀ (by positivity)]
  simpa only [mul_assoc,mul_comm,mul_left_comm] using H

/-- The factor left by Lemma 1 grows only linearly with n, as needed to
sum the component generating series within its prescribed disk. -/
theorem marker_entropy_le_exp {n : ℕ} (hn : 0 < n) :
    markerEntropy n ≤ Real.exp 1 * ((n:ℝ)+1) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hbase : ((n:ℝ)+1)/(n:ℝ) = 1+(n:ℝ)⁻¹ := by
    rw [add_div,div_self hnR.ne',one_div]
  calc markerEntropy n = ((((n:ℝ)+1)/(n:ℝ))^n) * ((n:ℝ)+1) := by
         unfold markerEntropy; rw [div_pow,pow_succ]; ring
       _ = (1 + (n:ℝ)⁻¹)^n * ((n:ℝ)+1) := by rw [hbase]
       _ ≤ _ := mul_le_mul_of_nonneg_right Real.one_add_inv_pow_le_exp (by positivity)

end KiwiLean.R418
