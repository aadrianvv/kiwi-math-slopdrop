import KiwiLean.R404.Dec23SpatialTestCount
import KiwiLean.R404.FlooredVolumeGrid
import Mathlib.Algebra.Order.Floor.Semifield
/-! Exact normalization of CCK counting measures, including the testing
cell prefactor. No continuum law can absorb an uncontrolled, possibly
oscillatory scalar into a claimed bare lattice amplitude. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory
open scoped ENNReal Topology

def cckCountingWeight (R den:ℝ):ℝ:=R⁻¹^2/den

theorem raw_cluster_weight_eq_cck {R den:ℝ} (rp:0<R) (dp:0<den) (n:ℕ):
    (n:ℝ)/R^volumeExponent=(R^armExponent*den)*(cckCountingWeight R den*(n:ℝ)):=by
  have E:R^volumeExponent*R^armExponent=R^2:=by
    rw [←Real.rpow_add rp,show volumeExponent+armExponent=(2:ℝ) by norm_num [volumeExponent,armExponent],Real.rpow_two]
  dsimp only [cckCountingWeight]
  field_simp [rp.ne',dp.ne',(Real.rpow_pos_of_pos rp volumeExponent).ne']
  linear_combination n*E

theorem calibrated_cell_average {R den:ℝ} (rp:0<R) (dp:0<den) (A:Finset Site) (E:Set Config) (ω:Config):
    cellAverage den⁻¹ A E ω = (R^2/(A.card:ℝ))*(cckCountingWeight R den*spatialBandCount A E ω):=by
  dsimp only [cellAverage,cckCountingWeight]
  rw [inv_pow]
  field_simp [rp.ne']
  <;> ring

/-- At fixed aperture beta the reciprocal core-area factor has a positive
ordinary limit, rather than only lying between two model-dependent constants. -/
theorem core_area_scale_limit (center:Site) {R:ℕ→ℝ} (rp:∀i,0<R i) (large:Tendsto R atTop atTop)
    {β:ℝ} (bp:0<β):
    Tendsto (fun n=>(R n)^2/((reservoirCore center ⌊β*R n⌋₊).card:ℝ)) atTop (𝓝 ((β/10)^2)⁻¹):=by
  let L:=fun n=>⌊β*R n⌋₊/20
  have lo:Tendsto (fun n=>(L n:ℝ)/R n) atTop (𝓝 (β/20)):=by
    have H:=floor_grid_tendsto rp large (show 0≤β/20 by positivity)
    apply H.congr
    intro n
    have Eq:(R n)*(β/20)=β*R n/20:=by ring
    simp only [Eq,Nat.floor_div_ofNat,L]
  have z:=tendsto_inv_atTop_zero.comp large
  have one:Tendsto (fun n=>(2*(L n:ℝ)+1)/R n) atTop (𝓝 (β/10)):=by
    have A:=(lo.const_mul 2).add z
    have val:2*(β/20)+0=β/10:=by ring
    rw [val] at A
    apply A.congr
    intro n
    dsimp only [Function.comp_apply]
    field_simp [(rp n).ne']
  have out:=(one.pow 2).inv₀ (pow_ne_zero 2 (show β/10≠0 by positivity))
  apply out.congr
  intro n
  rw [card_reservoirCore,div_pow,inv_div]
  push_cast
  rfl
#print axioms raw_cluster_weight_eq_cck
#print axioms calibrated_cell_average
#print axioms core_area_scale_limit
end KiwiLean.R404.Triangular.RecordCross
end
