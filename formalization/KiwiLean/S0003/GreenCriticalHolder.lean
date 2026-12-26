import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
/-! Critical Newtonian convolution can lose one logarithm in dimension
three. Uniformly for every 0<s≤R≤1, that error is bounded by the proper
Hölder defect, with a constant independent of the observation radius. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Green
open Real

theorem critical_log_holder {u s R α:ℝ} (up:0≤u) (sp:0<s) (sr:s≤R) (R1:R≤1)
    (a1:α<1) :
    s*(u+log (R/s)) ≤ (u+(1-α)⁻¹)*s^α:=by
  let δ:=1-α
  have ep:0<δ:=sub_pos.mpr a1
  have ip:0<1/s:=one_div_pos.mpr sp
  have hlog:log (R/s)≤log (1/s):=log_le_log (div_pos (sp.trans_le sr) sp)
    (div_le_div_of_nonneg_right R1 sp.le)
  have t:δ*log (1/s)≤(1/s)^δ:=by
    rw [←log_rpow ip δ]
    linarith [log_le_sub_one_of_pos (rpow_pos_of_pos ip δ)]
  have he:log (R/s)≤(1/s)^δ/δ:=hlog.trans
    ((le_div_iff₀ ep).mpr (by simpa only [mul_comm] using t))
  have hs:s≤s^α:=self_le_rpow_of_le_one sp.le (sr.trans R1) a1.le
  have id:s*((1/s)^δ)=s^α:=by
    rw [one_div,inv_rpow sp.le,←rpow_neg sp.le]
    conv_lhs => lhs;rw [←rpow_one s]
    rw [←rpow_add sp]
    exact congrArg (fun q:ℝ=>s^q) (by dsimp only [δ]; ring)
  calc
    _ ≤ s*u + s*((1/s)^δ / δ) := by
      rw [mul_add];exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he sp.le)
    _ = s*u + s^α/δ := by rw [←mul_div_assoc,id]
    _ ≤ (u+δ⁻¹)*s^α := by
      rw [add_mul,div_eq_mul_inv]
      nlinarith [mul_le_mul_of_nonneg_right hs up]

#print axioms critical_log_holder
end KiwiLean.S0003.Green
