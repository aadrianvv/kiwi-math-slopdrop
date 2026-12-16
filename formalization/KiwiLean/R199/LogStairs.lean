import KiwiLean.R199.SignContinuity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# R199: finite logarithmic staircases

On the compact interval from 0 to log X, cumulative sums at exp t
are finite sums of indicators. The same jump coefficients work for
the logarithmic integral and the discrete von Mangoldt average.
-/

namespace KiwiLean.R199.LogStairs

open Finset MeasureTheory Real
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

def stairs (c : ℕ → ℝ) (x : ℝ) := ∑ d ∈ segment ⌊x⌋₊, c d

private theorem as_sum {x X : ℝ} (hx : 0 < x) (le : x ≤ X) (c : ℕ → ℝ) :
    stairs c x = ∑ d ∈ segment ⌊X⌋₊, if (d:ℝ) ≤ x then c d else 0 := by
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext d
  rw [mem_filter,segment,segment,mem_Icc,mem_Icc,← Nat.le_floor_iff hx.le]
  have := Nat.floor_mono le
  omega

private def piece (c : ℕ → ℝ) (g : ℝ → ℝ) (d : ℕ) :=
  (Set.Ici (log d)).indicator (fun t => c d * g t)

private theorem exp_sum {t X : ℝ} (hx : 1 ≤ X) (ht : t ∈ Set.Icc 0 (log X))
    (c : ℕ → ℝ) (g : ℝ → ℝ) :
    stairs c (exp t) * g t = ∑ d ∈ segment ⌊X⌋₊, piece c g d t := by
  rw [as_sum (exp_pos _) ((exp_le_exp.mpr ht.2).trans_eq (exp_log (zero_lt_one.trans_le hx))),
    sum_mul]
  refine sum_congr rfl fun d hd => ?_
  have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d from (mem_Icc.mp hd).1)
  simp only [piece,Set.indicator,Set.mem_Ici,Real.log_le_iff_le_exp dp,ite_mul,zero_mul]

private theorem piece_int {X : ℝ} (hx : 1 ≤ X) (c : ℕ → ℝ) {g : ℝ → ℝ}
    (hi : IntervalIntegrable g volume 0 (log X)) (d : ℕ) :
    IntervalIntegrable (piece c g d) volume 0 (log X) :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le (log_nonneg hx)).mpr
    (((intervalIntegrable_iff_integrableOn_Icc_of_le (log_nonneg hx)).mp (hi.const_mul (c d))).indicator measurableSet_Ici)

theorem integrable {X : ℝ} (hx : 1 ≤ X) (c : ℕ → ℝ) {g : ℝ → ℝ}
    (hi : IntervalIntegrable g volume 0 (log X)) :
    IntervalIntegrable (fun t => stairs c (exp t)*g t) volume 0 (log X) := by
  refine (IntervalIntegrable.sum (segment ⌊X⌋₊) (fun d _ => piece_int hx c hi d)).congr ?_
  intro t ht
  rw [Set.uIoc_of_le (log_nonneg hx)] at ht
  rw [Finset.sum_apply]
  exact (exp_sum hx ⟨ht.1.le,ht.2⟩ c g).symm

theorem integral {X : ℝ} (hx : 1 ≤ X) (c : ℕ → ℝ) {g : ℝ → ℝ}
    (hi : IntervalIntegrable g volume 0 (log X)) :
    (∫ t in 0..log X, stairs c (exp t)*g t) =
      ∑ d ∈ segment ⌊X⌋₊, c d * ∫ t in log d..log X, g t := by
  have he : Set.EqOn (fun t => stairs c (exp t)*g t)
      (fun t => ∑ d ∈ segment ⌊X⌋₊, piece c g d t) (Set.uIcc 0 (log X)) := by
    rw [Set.uIcc_of_le (log_nonneg hx)]
    exact fun _ ht => exp_sum hx ht c g
  rw [intervalIntegral.integral_congr he,intervalIntegral.integral_finsetSum
    (fun d _ => piece_int hx c hi d)]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨lo,up⟩ := mem_Icc.mp hd
  have dp : (1:ℝ) ≤ d := by exact_mod_cast lo
  have h₁ := log_nonneg dp
  have h₂ := log_le_log (zero_lt_one.trans_le dp)
    ((Nat.cast_le.mpr up).trans (Nat.floor_le (zero_le_one.trans hx)))
  have eq : Set.Ici (log d) ∩ Set.Icc 0 (log X) = Set.Icc (log d) (log X) := by
    ext x; exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h₁.trans h.1,h.2⟩⟩
  rw [piece,intervalIntegral.integral_of_le (log_nonneg hx),← integral_Icc_eq_integral_Ioc,
    integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,eq,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h₂,
    intervalIntegral.integral_const_mul]

theorem unit_integral {X : ℝ} (hx : 1 ≤ X) (c : ℕ → ℝ) :
    (∫ t in 0..log X, stairs c (exp t)) = ∑ d ∈ segment ⌊X⌋₊, c d * log (X/d) := by
  have he := integral hx c (g := fun _ => 1) intervalIntegrable_const
  simp only [mul_one,intervalIntegral.integral_const,smul_eq_mul] at he
  refine he.trans (sum_congr rfl fun d hd => ?_)
  rw [log_div (zero_lt_one.trans_le hx).ne' (by exact_mod_cast Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hd).1)]

theorem inverted_integral {X : ℝ} (hx : 1 ≤ X) (c : ℕ → ℝ) :
    (∫ t in 0..log X, stairs c (exp t)/exp t) =
      ∑ d ∈ segment ⌊X⌋₊, c d * ((d:ℝ)⁻¹-X⁻¹) := by
  have hi : IntervalIntegrable (fun t => exp (-t)) volume 0 (log X) :=
    (continuous_exp.comp continuous_neg).intervalIntegrable _ _
  have he := integral hx c hi
  simp only [Real.exp_neg,← div_eq_mul_inv] at he
  refine he.trans (sum_congr rfl fun d hd => ?_)
  have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d from (mem_Icc.mp hd).1)
  rw [← show (∫ t in log d..log X, exp (-t)) = ∫ t in log d..log X, (exp t)⁻¹ by simp only [exp_neg],
    intervalIntegral.integral_comp_neg,integral_exp,exp_neg,exp_neg,exp_log dp,
    exp_log (zero_lt_one.trans_le hx)]

theorem discrete {X : ℝ} (hx : 1 ≤ X) (c w : ℕ → ℝ) :
    (∑ m ∈ segment ⌊X⌋₊, w m * stairs c (X/m)) =
      ∑ d ∈ segment ⌊X⌋₊, c d * ∑ m ∈ segment ⌊X/d⌋₊, w m := by
  have xp := zero_lt_one.trans_le hx
  have as (m : ℕ) (hm : m ∈ segment ⌊X⌋₊) :
      w m * stairs c (X/m) = ∑ d ∈ segment ⌊X⌋₊,
        if (d:ℝ) ≤ X/m then w m * c d else 0 := by
    have mp : (1:ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hm).1
    rw [as_sum (div_pos xp (zero_lt_one.trans_le mp)) (div_le_self xp.le mp),mul_sum]
    simp only [mul_ite,mul_zero]
  rw [sum_congr rfl as,sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have dp : (1:ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hd).1
  have h := as_sum (div_pos xp (zero_lt_one.trans_le dp)) (div_le_self xp.le dp) w
  unfold stairs at h
  rw [h,mul_sum]
  apply sum_congr rfl
  intro m hm
  have mp : (1:ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hm).1
  simp only [le_div_iff₀ (zero_lt_one.trans_le mp),le_div_iff₀ (zero_lt_one.trans_le dp),
    ite_mul,zero_mul,mul_comm (d:ℝ),mul_comm (c d)]

theorem mangoldt_average {X : ℝ} (hx : 1 ≤ X) (c : ℕ → ℝ) :
    |(∑ m ∈ segment ⌊X⌋₊, Λ m / (m:ℝ) * stairs c (X/m)) -
      ∫ t in 0..log X, stairs c (exp t)| ≤ 7 * ∑ d ∈ segment ⌊X⌋₊, |c d| := by
  rw [discrete hx c (fun m => Λ m / (m:ℝ)),unit_integral hx c,
    ← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  obtain ⟨lo,up⟩ := mem_Icc.mp hd
  have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d from lo)
  have he := mangoldtMass_bound ((one_le_div dp).mpr
    ((Nat.cast_le.mpr up).trans (Nat.floor_le (zero_le_one.trans hx))))
  rw [← mul_sub,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr (by unfold mangoldtMass at he; constructor <;>
    linarith)) (abs_nonneg _)

end
end KiwiLean.R199.LogStairs
