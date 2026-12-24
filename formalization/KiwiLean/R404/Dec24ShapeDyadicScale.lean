import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/-! Explicit constants when a dyadic terminal radius lies within a
factor two of ηR. The terminal price is uniform over R while η is held
fixed; the short-radius price vanishes as η decreases. -/
noncomputable section
namespace KiwiLean.R404.Shape
open Real

theorem choose_small_fraction {C q ε:ℝ} (cp:0≤C) (qp:0<q) (ep:0<ε) :
    ∃ η:ℝ,0<η ∧ η≤1 ∧ C*η^q≤ε := by
  let t:=ε/(C+1)
  have dp:0<C+1:=by linarith
  have tp:0<t:=div_pos ep dp
  let η:=min 1 (t^(1/q))
  have epos:0<η:=lt_min zero_lt_one (Real.rpow_pos_of_pos tp _)
  have small : η^q≤t := by
    calc
      _ ≤ (t^(1/q))^q := Real.rpow_le_rpow epos.le (min_le_right _ _) qp.le
      _ = t := by rw [←Real.rpow_mul tp.le,one_div_mul_cancel qp.ne',Real.rpow_one]
  refine ⟨η,epos,min_le_left _ _,(mul_le_mul_of_nonneg_left small cp).trans ?_⟩
  change C*(ε/(C+1))≤ε
  rw [←mul_div_assoc]
  exact (div_le_iff₀ dp).mpr (by nlinarith only [ep])

theorem scaled_terminal_power {R r η C a d:ℝ} (rp:0<r) (Rp:0<R) (ηp:0<η) (ep:0≤a+2*d)
    (cp:0≤C) (cover:η*R≤2*r) :
    R^(a+d)*(C*r^(-(a+2*d))) ≤ (C*(2/η)^(a+2*d))/R^d := by
  let t:=2/η
  have tp:0<t:=div_pos (by norm_num) ηp
  have big : R≤t*r := by
    have H := (le_div_iff₀ ηp).mpr (by linarith only [cover] : R*η≤2*r)
    exact H.trans_eq (by dsimp only [t];ring)
  have B := Real.rpow_le_rpow Rp.le big ep
  rw [Real.mul_rpow tp.le rp.le] at B
  have rat := (div_le_iff₀ (Real.rpow_pos_of_pos rp (a+2*d))).mpr B
  apply (le_div_iff₀ (Real.rpow_pos_of_pos Rp d)).mpr
  calc
    _ = C*(R^(a+2*d)/r^(a+2*d)) := by
      have hx : R^(a+d)*R^d=R^(a+2*d) := by rw [←Real.rpow_add Rp];congr 1;ring
      rw [Real.rpow_neg rp.le,←hx]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left rat cp

#print axioms choose_small_fraction
#print axioms scaled_terminal_power
end KiwiLean.R404.Shape
end
