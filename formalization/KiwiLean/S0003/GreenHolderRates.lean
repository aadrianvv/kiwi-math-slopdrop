import KiwiLean.S0003.LogRates
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
/-! The local Green law in an ordinary moving chart may have a genuinely
Hölder defect (the three-dimensional parametrix can lose a logarithm).
Any *fixed positive* exponent makes exactly the same saddle error negligible;
the power-spacing condition is unchanged and comes only from distinct balls. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Green
open Real Filter
open scoped Topology
variable {ι : Type*} {l : Filter ι} {r : ι → ℝ} {β d : ℕ}

theorem holder_outer_decay (hr : Tendsto r l (𝓝[>] 0)) {α : ℝ} (ha : 0 < α) (J p : ℝ) :
    Tendsto (fun i => log (1/r i)^p * (outerRadius J (r i))^α) l (𝓝 0) := by
  refine (Filter.Tendsto.rpow_const_nhds_zero (outer_decay hr J (p / α)) ha).congr' ?_
  filter_upwards [hr.eventually self_mem_nhdsWithin,
    (radius_log hr).eventually (eventually_gt_atTop 0)] with i hi ht
  have hp : 0 < r i := hi
  have hD : 0 ≤ outerRadius J (r i) := by
    unfold outerRadius
    exact mul_nonneg hp.le (rpow_nonneg ht.le _)
  rw [mul_rpow (rpow_nonneg ht.le _) hD,
    ← rpow_mul ht.le, div_mul_cancel₀ _ (ne_of_gt ha)]

def holderDeviation (β : ℕ) (α J a b c r : ℝ) : ℝ :=
  a * (outerRadius J r)^α + b * (r / outerRadius J r)^β + c * r^β

theorem holder_deviation_rate (hr : Tendsto r l (𝓝[>] 0)) (hb : 0 < β)
    {α J p : ℝ} (ha : 0 < α) (h : p < J * β) (a b c : ℝ) :
    Tendsto (fun i => log (1/r i)^p * holderDeviation β α J a b c (r i)) l (𝓝 0) := by
  have H := (((holder_outer_decay hr ha J p).const_mul a).add
    ((cross_decay hr h).const_mul b)).add ((log_power_decay hr hb p).const_mul c)
  simp only [mul_zero,add_zero] at H
  exact H.congr fun _ => by unfold holderDeviation;ring

theorem holder_exponent_rate (hr : Tendsto r l (𝓝[>] 0)) (hb : 0 < β) (hd : 0 < d)
    {α J p : ℝ} (ha : 0 < α) (h : p+1 < J * β) (a b c A x : ℝ) :
    Tendsto (fun i => log (1/r i)^p * ((center d A (r i) + x) *
      holderDeviation β α J a b c (r i))) l (𝓝 0) := by
  have B := (center_ratio hd hr A).add ((radius_log hr).const_div_atTop x)
  have L := B.mul (holder_deviation_rate hr hb ha h a b c)
  rw [mul_zero] at L
  apply L.congr'
  filter_upwards [(radius_log hr).eventually (eventually_gt_atTop 0)] with i hi
  rw [rpow_add hi,rpow_one]
  field_simp

#print axioms holder_outer_decay
#print axioms holder_deviation_rate
#print axioms holder_exponent_rate
end KiwiLean.S0003.Green
