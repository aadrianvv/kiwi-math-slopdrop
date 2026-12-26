import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic
/-! An actual vanishing boundary (not area) budget uniform in all
integer mesh multipliers. With 8t^9+1 intervals per rim side, a
fine width n, relay radius n t^8−1, and macroscopic cutoff n t^9,
the price of the entire one-dimensional four-arm union is O(1/t).
Only a fixed number of one-arm corner prices is added. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Filter
open scoped Topology
noncomputable section

def regularRatio (n t:ℕ):ℝ:=((n+2:ℕ):ℝ)/((n*t^8-1:ℕ):ℝ)
def cornerRatio (n t:ℕ):ℝ:=((n+(n*t^8-1+2):ℕ):ℝ)/((n*t^9:ℕ):ℝ)

theorem physical_gate_ratios {n t:ℕ}(np:2≤n)(tp:1≤t):
    regularRatio n t≤6/(t:ℝ)^8 ∧ cornerRatio n t≤3/(t:ℝ):=by
  let h:=n*t^8-1
  have posT:0<(t:ℝ):=by exact_mod_cast (show 0<t by omega)
  have nn:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have tn:1≤t^8:=Nat.one_le_pow _ _ tp
  have big:2≤n*t^8:=le_trans np (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left n tn)
  have hh:1≤h:=by dsimp only [h];omega
  have sum:h+1=n*t^8:=by dsimp only [h];omega
  have sumR:(h:ℝ)+1=(n:ℝ)*(t:ℝ)^8:=by exact_mod_cast sum
  have hR:(1:ℝ)≤h:=by exact_mod_cast hh
  have nR:(1:ℝ)≤n:=by exact_mod_cast (show 1≤n by omega)
  have nH:(n:ℝ)≤(n:ℝ)*(t:ℝ)^8:=by exact_mod_cast (show n≤n*t^8 by simpa only [Nat.mul_one] using Nat.mul_le_mul_left n tn)
  constructor
  · change ((n+2:ℕ):ℝ)/(h:ℝ)≤6/(t:ℝ)^8
    apply (div_le_div_iff₀ (lt_of_lt_of_le zero_lt_one hR) (pow_pos posT 8)).mpr
    push_cast
    calc ((n:ℝ)+2)*(t:ℝ)^8≤(3*n)*t^8:=mul_le_mul_of_nonneg_right (by linarith only [nR]) (pow_nonneg posT.le 8)
         _≤6*(h:ℝ):=by nlinarith only [sumR,hR]
  change ((n+(h+2):ℕ):ℝ)/((n*t^9:ℕ):ℝ)≤3/(t:ℝ)
  push_cast
  apply (div_le_div_iff₀ (mul_pos nn (pow_pos posT 9)) posT).mpr
  calc ((n:ℝ)+((h:ℝ)+2))*t≤(3*((n:ℝ)*(t:ℝ)^8))*t:=
          mul_le_mul_of_nonneg_right (by linarith only [sumR,hR,nH]) posT.le
       _=3*((n:ℝ)*(t:ℝ)^9):=by ring

theorem regular_price_bound {n t:ℕ}(np:2≤n)(tp:1≤t):
    ((8*t^9+1:ℕ):ℝ)*regularRatio n t^(5/4:ℝ)≤(9*6^(5/4:ℝ))/(t:ℝ):=by
  have pos:0<(t:ℝ):=by exact_mod_cast (show 0<t by omega)
  have huge:(1:ℝ)≤(t:ℝ)^9:=by exact_mod_cast Nat.one_le_pow 9 t tp
  have pf:(t:ℝ)≠0:=pos.ne'
  have cost:=Real.rpow_le_rpow (by unfold regularRatio; positivity) (physical_gate_ratios np tp).1 (by norm_num:0≤(5/4:ℝ))
  have poweq:((t:ℝ)^8)^(5/4:ℝ)=(t:ℝ)^10:=by
    rw [←Real.rpow_natCast (t:ℝ) 8,←Real.rpow_mul pos.le,←Real.rpow_natCast (t:ℝ) 10]
    norm_num
  have up:((8*t^9+1:ℕ):ℝ)≤9*(t:ℝ)^9:=by push_cast;linarith
  calc _≤(9*(t:ℝ)^9)*((6/(t:ℝ)^8)^(5/4:ℝ)):=mul_le_mul up cost (Real.rpow_nonneg (by unfold regularRatio;positivity) _) (by positivity)
       _= _:=by
           rw [Real.div_rpow (by norm_num:0≤(6:ℝ)) (pow_nonneg pos.le 8),poweq]
           field_simp

def combinedBudget (A B ξ:ℝ)(n t:ℕ):ℝ:=
  A*(((8*t^9+1:ℕ):ℝ)*regularRatio n t^(5/4:ℝ))+B*cornerRatio n t^ξ

theorem uniform_vanishing_budget {A B ξ:ℝ}(pa:0≤A)(pb:0≤B)(px:0<ξ){ε:ℝ}(ep:0<ε):
    ∀ᶠ t:ℕ in atTop,∀n:ℕ,2≤n→combinedBudget A B ξ n t<ε:=by
  have inv:Tendsto (fun t:ℕ=>(t:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have small:Tendsto (fun t:ℕ=>(3/(t:ℝ))^ξ) atTop (𝓝 0):=by
    have d:Tendsto (fun t:ℕ=>3/(t:ℝ)) atTop (𝓝 0):=by simpa only [div_eq_mul_inv,mul_zero] using inv.const_mul (3:ℝ)
    simpa only [Real.zero_rpow px.ne'] using d.rpow_const (p:=ξ) (Or.inr px.le)
  have bound:Tendsto (fun t:ℕ=>A*((9*6^(5/4:ℝ))/(t:ℝ))+B*(3/(t:ℝ))^ξ) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero,add_zero] using ((inv.const_mul (9*6^(5/4:ℝ):ℝ)).const_mul A).add (small.const_mul B)
  filter_upwards [bound.eventually_lt_const ep,eventually_ge_atTop (1:ℕ)] with t ht tp n hn
  apply lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left (regular_price_bound hn tp) pa) ?_) ht
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by unfold cornerRatio;positivity) (physical_gate_ratios hn tp).2 px.le) pb

#print axioms regular_price_bound
#print axioms uniform_vanishing_budget
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
