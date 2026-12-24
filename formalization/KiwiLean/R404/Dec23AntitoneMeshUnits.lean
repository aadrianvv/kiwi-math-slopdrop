import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.FieldSimp
/-! Passage from the reciprocal-integer lattice mesh to arbitrary real
spatial scale for an actual monotone probability. -/
noncomputable section
namespace KiwiLean.R404
open Real Filter
open scoped Topology

theorem real_power_limit_from_antitone_nat {a c:ℝ}{P:ℝ→ℝ}
    (anti:∀x y:ℝ,0≤x→x≤y→P y≤P x)
    (native:Tendsto (fun n:ℕ=>(n:ℝ)^a*P (n:ℝ)) atTop (𝓝 c)):
    Tendsto (fun r:ℝ=>r^a*P r) atTop (𝓝 c):=by
  have nfloor:Tendsto (fun r:ℝ=>⌊r⌋₊) atTop atTop:=tendsto_nat_floor_atTop
  have ratio:Tendsto (fun r:ℝ=>(⌊r⌋₊:ℝ)/r) atTop (𝓝 1):=tendsto_nat_floor_div_atTop
  have cast (n:ℝ→ℕ)(grow:Tendsto n atTop atTop)
      (atOne:Tendsto (fun r:ℝ=>(n r:ℝ)/r) atTop (𝓝 1)):
      Tendsto (fun r:ℝ=>r^a*P (n r:ℝ)) atTop (𝓝 c):=by
    have divPower:Tendsto (fun r:ℝ=>((n r:ℝ)/r)^a) atTop (𝓝 1):=by
      simpa only [Function.comp_def,Real.one_rpow] using
        (Real.continuousAt_rpow_const 1 a (Or.inl one_ne_zero)).tendsto.comp atOne
    have H:=(native.comp grow).div divPower one_ne_zero
    rw [div_one] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ),grow.eventually_gt_atTop 0] with r rp pos
    have np:0<(n r:ℝ):=Nat.cast_pos.mpr pos
    change (n r:ℝ)^a*P (n r:ℝ)/((n r:ℝ)/r)^a=r^a*P (n r:ℝ)
    rw [Real.div_rpow np.le rp.le];field_simp [(Real.rpow_pos_of_pos np a).ne',(Real.rpow_pos_of_pos rp a).ne']
  have next:Tendsto (fun r:ℝ=>⌊r⌋₊+1) atTop atTop:=(tendsto_add_atTop_nat 1).comp nfloor
  have nextRatio:Tendsto (fun r:ℝ=>((⌊r⌋₊+1:ℕ):ℝ)/r) atTop (𝓝 1):=by
    simpa only [Nat.cast_add,Nat.cast_one,add_div,one_div,add_zero] using ratio.add (tendsto_inv_atTop_zero: Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (cast _ next nextRatio) (cast _ nfloor ratio)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with r rp
    exact mul_le_mul_of_nonneg_left (anti _ _ rp (by simpa using (Nat.lt_floor_add_one r).le)) (Real.rpow_nonneg rp _)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with r rp
    exact mul_le_mul_of_nonneg_left (anti _ _ (Nat.cast_nonneg _) (Nat.floor_le rp)) (Real.rpow_nonneg rp _)

#print axioms real_power_limit_from_antitone_nat
end KiwiLean.R404
end
