import KiwiLean.S0003.CenterShift
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Scale separation at D = r log(1/r)^J. The error bound in (3)
can be made smaller than any prescribed inverse logarithmic power
even after multiplication by the fluctuation level. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Green
open Real Filter
open scoped Topology

variable {ι : Type*} {l : Filter ι} {r : ι → ℝ} {β : ℕ}

def outerRadius (J r : ℝ) := r * log (1/r) ^ J

lemma log_power_decay (hr : Tendsto r l (𝓝[>] 0)) (hb : 0 < β) (p : ℝ) :
    Tendsto (fun i => log (1/r i)^p * r i ^ β) l (𝓝 0) := by
  apply ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p β (by positivity)).comp
    (radius_log hr)).congr'
  filter_upwards [hr.eventually self_mem_nhdsWithin] with i hi
  have hp : 0 < r i := hi
  simp only [Function.comp_apply,one_div,log_inv,neg_mul_neg,exp_nat_mul,exp_log hp]

lemma outer_decay (hr : Tendsto r l (𝓝[>] 0)) (J p : ℝ) :
    Tendsto (fun i => log (1/r i)^p * outerRadius J (r i)) l (𝓝 0) := by
  apply (log_power_decay hr (by decide : 0 < 1) (p+J)).congr'
  filter_upwards [(radius_log hr).eventually (eventually_gt_atTop 0)] with i hi
  rw [rpow_add hi,pow_one,outerRadius]
  ring

lemma cross_decay (hr : Tendsto r l (𝓝[>] 0)) {J p : ℝ} (h : p < J * β) :
    Tendsto (fun i => log (1/r i)^p * (r i / outerRadius J (r i))^β) l (𝓝 0) := by
  apply ((tendsto_rpow_neg_atTop (sub_pos.mpr h)).comp (radius_log hr)).congr'
  filter_upwards [hr.eventually self_mem_nhdsWithin,
    (radius_log hr).eventually (eventually_gt_atTop 0)] with i hi hL
  have hp : 0 < r i := hi
  have eq : r i / outerRadius J (r i) = (log (1/r i)^J)⁻¹ := by
    unfold outerRadius
    field_simp
  simp only [Function.comp_apply,neg_sub,eq,inv_pow]
  rw [rpow_sub hL, rpow_mul hL.le, rpow_natCast, div_eq_mul_inv]

end KiwiLean.S0003.Green
