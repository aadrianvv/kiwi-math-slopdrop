import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic
/-! Polynomial weighting costs nothing against the actual thermal
Chernoff and occupancy prices, even with the logarithmic variance bill. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real Filter
open scoped Topology

theorem log_chernoff_flat {B:ℝ}(bp:0<B)(C s:ℝ):
    Tendsto (fun r:ℝ=>r^s*(2*(B*r^12+1)*exp (-(r/8)+C*(1+log (B*r^12))))) atTop (𝓝 0):=by
  let E:=2*exp (C*(1+log B))
  have p:(0:ℝ)<1/8:=by norm_num
  have H:=((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s+12+12*C) (1/8) p).const_mul (E*B)).add
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s+12*C) (1/8) p).const_mul E)
  simp only [mul_zero,add_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  have eq:exp (-(r/8)+C*(1+log (B*r^12)))=
    exp (C*(1+log B))*r^(12*C)*exp (-(1/8:ℝ)*r):=by
    rw [rpow_def_of_pos rp,←exp_add,←exp_add,log_mul bp.ne' (pow_ne_zero _ rp.ne'),log_pow]
    congr 1;ring
  rw [eq,rpow_add rp,rpow_add rp,rpow_add rp]
  rw [show r^(12:ℝ)=r^(12:ℕ) by norm_num]
  dsimp only [E]
  ring

theorem occupation_flat {B:ℝ}(bp:0<B)(s:ℝ):
    Tendsto (fun r:ℝ=>r^s*(2*exp (-r/B))) atTop (𝓝 0):=by
  have H:=(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s B⁻¹ (inv_pos.mpr bp)).const_mul 2
  simp only [mul_zero] at H
  refine H.congr' (Eventually.of_forall fun r=>?_ )
  rw[show -B⁻¹*r=-r/B by ring]
  ring

theorem dilation_vanishes (c b:ℝ):
    Tendsto (fun r:ℝ=>exp (4/(c*exp (-b)*r))) atTop (𝓝 1):=by
  have H:(Tendsto (fun r:ℝ=>(4/(c*exp (-b)))*r⁻¹) atTop (𝓝 0)):=by
    simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul (4/(c*exp (-b)))
  have E: Tendsto (fun r:ℝ=>exp ((4/(c*exp (-b)))*r⁻¹)) atTop (𝓝 1):= by
    simpa only [Function.comp_def,exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp H
  exact E.congr (fun r=>by congr 1;ring)

#print axioms log_chernoff_flat
#print axioms occupation_flat
#print axioms dilation_vanishes
end KiwiLean.R007.BlockFourier.Temperature


