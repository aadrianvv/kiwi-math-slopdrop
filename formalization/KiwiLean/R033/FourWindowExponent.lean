import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
/-! An elementary long-window exponent transfer; no stochastic rate is assumed
unless the caller supplies the corresponding true survival limit. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Filter Real
open scoped Topology
def linearDegree (C:ℝ) (m:ℕ):ℝ:=1+C*(2*(m:ℝ)+1)
theorem linearDegree_pos {C:ℝ} (hC:0<C) (m:ℕ):0<linearDegree C m:=by dsimp [linearDegree]; positivity
theorem linearDegree_tendsto {C:ℝ} (hC:0<C):Tendsto (linearDegree C) atTop atTop:=by
  have N:Tendsto (fun m:ℕ=>(m:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have V:Tendsto (fun m:ℕ=>2*(m:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun m=>by linarith only [Nat.cast_nonneg (α:=ℝ) m]) N
  exact tendsto_atTop_mono (fun m=>by dsimp [linearDegree];linarith) (V.const_mul_atTop hC)
theorem four_power_lower {p:ℝ→ℝ} {C b ε:ℝ} (hC:0<C) (ep:0<ε)
    (pos:∀ᶠt in atTop,0<p t)
    (rate:Tendsto (fun t=>-log (p t)/t) atTop (𝓝 b)):
    ∀ᶠm:ℕ in atTop,(linearDegree C m)^(-(4*b+ε))≤(p (log (linearDegree C m)))^4 := by
  let T:ℕ→ℝ:=fun m=>log (linearDegree C m)
  have ht:Tendsto T atTop atTop:=tendsto_log_atTop.comp (linearDegree_tendsto hC)
  have up:=(rate.comp ht).eventually_lt_const (show b<b+ε/4 by linarith)
  filter_upwards [up,ht.eventually pos,ht.eventually_gt_atTop 0] with m lup ps tp
  change -log (p (T m))/(T m)<b+ε/4 at lup
  have l:-(b+ε/4)*T m≤log (p (T m)):=by linarith only [(div_lt_iff₀ tp).1 lup]
  have P:exp (-(b+ε/4)*T m)≤p (T m):=(exp_le_exp.mpr l).trans_eq (exp_log ps)
  rw [rpow_def_of_pos (linearDegree_pos hC m)]
  calc exp (log (linearDegree C m)* -(4*b+ε)) = (exp (-(b+ε/4)*T m))^4 := by
         rw [←Real.exp_nat_mul];congr 1;dsimp [T];ring
       _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le P 4
#print axioms four_power_lower
end KiwiLean.R033
