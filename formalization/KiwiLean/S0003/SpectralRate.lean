import KiwiLean.S0003.LogRates
import KiwiLean.S0003.AtlasScale

/-! Scale estimate for the logarithmic error in the avoidance exponent. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Green
open Real Filter
open scoped Topology

variable {ι : Type*} {l : Filter ι} {r : ι → ℝ} {β d : ℕ}

def deviation (β : ℕ) (J a b c r : ℝ) :=
  a * outerRadius J r + b * (r / outerRadius J r)^β + c * r^β

theorem deviation_rate (hr : Tendsto r l (𝓝[>] 0)) (hb : 0 < β)
    {J p : ℝ} (h : p < J * β) (a b c : ℝ) :
    Tendsto (fun i => log (1/r i)^p * deviation β J a b c (r i)) l (𝓝 0) := by
  have H := (((outer_decay hr J p).const_mul a).add
    ((cross_decay hr h).const_mul b)).add ((log_power_decay hr hb p).const_mul c)
  simp only [mul_zero,add_zero] at H
  exact H.congr fun _ => by unfold deviation;ring

theorem exponent_rate (hr : Tendsto r l (𝓝[>] 0)) (hb : 0 < β) (hd : 0 < d)
    {J p : ℝ} (h : p+1 < J * β) (a b c A x : ℝ) :
    Tendsto (fun i => log (1/r i)^p * (level d A (r i) x * deviation β J a b c (r i)))
      l (𝓝 0) := by
  have B := (center_ratio hd hr A).add ((radius_log hr).const_div_atTop x)
  have L := B.mul (deviation_rate hr hb h a b c)
  rw [mul_zero] at L
  apply L.congr'
  filter_upwards [(radius_log hr).eventually (eventually_gt_atTop 0)] with i hi
  rw [rpow_add hi,rpow_one,level]
  field_simp

end KiwiLean.S0003.Green
