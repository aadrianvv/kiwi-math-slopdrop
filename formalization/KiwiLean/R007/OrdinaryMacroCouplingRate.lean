import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
/-! An actual vanishing normalized macro tolerance AND a vanishing relative
bill.  Any polynomial local gain works; this file records explicit choices
for the native 1/192 dyadic strong approximation. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Filter Real
open scoped Topology

theorem dyadic_count_over_power {a:ℝ}(ap:0<a):
    Tendsto (fun n:ℕ=>((Nat.log 2 n:ℝ)+1)/(n:ℝ)^a) atTop (𝓝 0):=by
  have large:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have H:Tendsto (fun n:ℕ=>log (n:ℝ)/(n:ℝ)^a) atTop (𝓝 0):=
    (isLittleO_log_rpow_atTop ap).tendsto_div_nhds_zero.comp large
  have I:Tendsto (fun n:ℕ=>1/(n:ℝ)^a) atTop (𝓝 0):=by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop ap).comp large)
  apply squeeze_zero (fun n=>by positivity) (g:=fun n:ℕ=>(log (n:ℝ)/(n:ℝ)^a)/(log 2)+1/(n:ℝ)^a)
  · intro n
    have H₁:((Nat.log 2 n:ℝ)+1)≤log (n:ℝ)/log 2+1:=by
      simpa only [Real.logb, Nat.cast_ofNat] using add_le_add_left (Real.natLog_le_logb n 2) 1
    have E:=div_le_div_of_nonneg_right H₁ (Real.rpow_nonneg (Nat.cast_nonneg n) a)
    linarith only [E,show (log (n:ℝ)/log 2+1)/(n:ℝ)^a=
        (log (n:ℝ)/(n:ℝ)^a)/(log 2)+1/(n:ℝ)^a by ring]
  · simpa only [zero_div,zero_add] using (H.div_const (log 2)).add I

def macroCeiling (m:ℕ):ℝ:=(m:ℝ)^((1/2:ℝ)-1/384)

theorem macro_ceiling_disappears :
    Tendsto (fun m:ℕ=>2*((Nat.log 2 m:ℝ)+1)*macroCeiling m/sqrt m) atTop (𝓝 0):=by
  have A:=(dyadic_count_over_power (a:=1/384) (by norm_num)).const_mul 2
  apply (show Tendsto (fun m:ℕ=>2*(((Nat.log 2 m:ℝ)+1)/(m:ℝ)^((1/384):ℝ))) atTop (𝓝 0) by simpa using A).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with m h
  have B:0<(m:ℝ):=by exact_mod_cast h
  dsimp only [macroCeiling]
  rw [sqrt_eq_rpow]
  have E:(m:ℝ)^((1/2:ℝ)-1/384)=(m:ℝ)^(1/2:ℝ)/(m:ℝ)^(1/384:ℝ):=Real.rpow_sub B _ _
  rw [E];field_simp [(rpow_pos_of_pos B (1/2:ℝ)).ne',(rpow_pos_of_pos B (1/384:ℝ)).ne']

#print axioms dyadic_count_over_power
#print axioms macro_ceiling_disappears
end KiwiLean.R007.BlockApprox
