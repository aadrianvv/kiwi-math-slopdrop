import KiwiLean.R398.RadialSummable
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The endpoint as a ratio of Euler products

A finite telescoping identity shifts the lower parameter. The boundary
term vanishes along even truncations, and the shifted sums tend to one
by dominated convergence. This gives an elementary summation argument
valid for complex upper parameters of arbitrary size.
-/

namespace KiwiLean.R398.Arm.Transform.Radial

open KiwiLean.R404.Triangular Complex Set Filter Finset
open scoped Real Topology
noncomputable section

def endpoint (s : ℂ) (j : ℕ) := ∑' n, coeff s j n

def factor (s : ℂ) (j : ℕ) : ℂ := (lower j:ℂ) * (lower j - 2/3) + 4/3*s

theorem factor_zero (j : ℕ) : factor 0 j = (lower j:ℂ) * (lower j-2/3) := by
  simp [factor]

theorem contiguous (s : ℂ) (j n : ℕ) :
    factor 0 j * coeff s j n - factor s j * coeff s (j+1) n =
      lower j * ((n:ℂ) * coeff s j n - ((n:ℂ)+1) * coeff s j (n+1)) := by
  apply mul_left_cancel₀ (lower_ne j n)
  rw [factor_zero]
  have h := coeff_succ s j n
  unfold quad at h
  unfold factor
  linear_combination -((lower j:ℂ) * (lower j - 2/3) + 4/3*s) * (coeff_shift s j n) + (lower j:ℂ) * h

theorem contiguous_sum (s : ℂ) (j m : ℕ) :
    factor 0 j * (∑ n ∈ range m, coeff s j n) - factor s j * (∑ n ∈ range m, coeff s (j+1) n) =
      -(lower j:ℂ) * (m * coeff s j m) := by
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  simp_rw [contiguous]
  rw [← mul_sum]
  have telesc := sum_range_sub' (fun n : ℕ => (n:ℂ)*coeff s j n) m
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_mul,zero_sub] at telesc
  rw [telesc,mul_neg,neg_mul]

theorem endpoint_step (s : ℂ) (j : ℕ) :
    factor 0 j * endpoint s j = factor s j * endpoint s (j+1) := by
  have a (k : ℕ) := ((coeff_summable s k).of_norm.hasSum.tendsto_sum_nat).comp double_tends
  have t := ((a j).const_mul (factor 0 j)).sub ((a (j+1)).const_mul (factor s j))
  have b := (coeff_last s j).const_mul (-(lower j:ℂ))
  rw [mul_zero] at b
  exact sub_eq_zero.mp (tendsto_nhds_unique t (b.congr fun n => (contiguous_sum s j (n+n)).symm))

theorem endpoint_prod (s : ℂ) (m : ℕ) :
    (∏ j ∈ range m, factor 0 j) * endpoint s 0 =
      (∏ j ∈ range m, factor s j) * endpoint s m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ,prod_range_succ,mul_right_comm _ (factor 0 m),ih,
      mul_assoc,mul_comm (endpoint s m),endpoint_step,mul_assoc]

theorem coeff_limit (s : ℂ) (n : ℕ) :
    Tendsto (fun j => coeff s j n) atTop (𝓝 (if n = 0 then 1 else 0)) := by
  cases n with
  | zero => simp [coeff]
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero _)]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      _ (tendsto_natCast_atTop_atTop.const_div_atTop (‖quad s n‖ * ‖coeff s 0 n‖))
    filter_upwards [eventually_gt_atTop (0:ℕ)] with j jp
    apply (le_div_iff₀ (Nat.cast_pos.mpr jp : (0:ℝ) < j)).mpr
    have le : (j:ℝ) ≤ ((n:ℝ)+1) * (lower j+n) := by
      unfold lower
      nlinarith [Nat.cast_nonneg (α := ℝ) j,Nat.cast_nonneg (α := ℝ) n]
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_right le (norm_nonneg _)).trans ?_
    rw [coeff_norm]
    exact mul_le_mul_of_nonneg_left (coeff_anti s n (Nat.zero_le j)) (norm_nonneg _)

theorem endpoint_limit (s : ℂ) : Tendsto (endpoint s) atTop (𝓝 1) := by
  have h := tendsto_tsum_of_dominated_convergence (f := coeff s) (coeff_summable s 0)
    (coeff_limit s) (Eventually.of_forall fun j n => coeff_anti s n (Nat.zero_le j))
  simp only [tsum_ite_eq] at h
  exact h

end
end KiwiLean.R398.Arm.Transform.Radial
