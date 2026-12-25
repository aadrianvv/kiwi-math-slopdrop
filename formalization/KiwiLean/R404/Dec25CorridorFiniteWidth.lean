import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Decay when the number of angular divisions is chosen before
the microscopic mesh. No convergence input for the cell observations. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
open Filter Real
open scoped Topology

theorem panel_quarter_rate {n r h:ℕ}(np:0<n)(hp:0<h)(coarse:n*r≤8*h):
    ((r:ℝ)/h)^(1/4:ℝ) ≤ (8:ℝ)^(1/4:ℝ)*(n:ℝ)^(-(1/4:ℝ)):=by
  have hn:0<(n:ℝ):=by exact_mod_cast np
  have hh:0<(h:ℝ):=by exact_mod_cast hp
  have b:(r:ℝ)/h ≤ 8/n:=by
    rw [div_le_div_iff₀ hh hn]
    rw [mul_comm (r:ℝ)]
    exact_mod_cast coarse
  calc _ ≤ ((8:ℝ)/n)^(1/4:ℝ):=Real.rpow_le_rpow (by positivity) b (by norm_num)
       _ = _:=by rw [Real.div_rpow (by norm_num) hn.le,Real.rpow_neg hn.le, div_eq_mul_inv]

theorem panel_decay (C:ℝ):
    Tendsto (fun n:ℕ=>C*(n:ℝ)^(-(1/4:ℝ))) atTop (𝓝 0):=by
  simpa only [mul_zero, Function.comp_apply] using
    ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).comp tendsto_natCast_atTop_atTop).const_mul C

#print axioms panel_quarter_rate
#print axioms panel_decay
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
end
