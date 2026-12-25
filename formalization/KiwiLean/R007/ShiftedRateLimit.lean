import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Real Filter
open scoped Topology

theorem shifted_scaled_limit {Y : ℝ→ℝ} {θ d : ℝ}
    (H : Tendsto (fun s=>exp (θ*s)*Y s) atTop (𝓝 d)) (L p : ℝ) :
  Tendsto (fun t => exp (θ*t)*Y (t-2*L)/p) atTop (𝓝 (exp (θ*(2*L))*d/p)) := by
  have shift : Tendsto (fun t : ℝ=>t-2*L) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-(2*L)) tendsto_id
  apply (((H.comp shift).const_mul (exp (θ*(2*L)))).div_const p).congr
  intro t;change exp (θ*(2*L))*(exp (θ*(t-2*L))*Y (t-2*L))/p=_
  rw [←mul_assoc,←exp_add,show θ*(2*L)+θ*(t-2*L)=θ*t by ring]
#print axioms shifted_scaled_limit
end KiwiLean.R007.Gaussian
