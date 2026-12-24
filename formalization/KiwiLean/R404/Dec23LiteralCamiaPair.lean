import KiwiLean.R404.Dec23CamiaPublishedConnections
import KiwiLean.R404.Dec23PeriodicClipping
/-! Genuine positive microscopic pair calibration at an arbitrary pair of
physical floor sites. Uses exactly Camia's published critical multipoint
limit and the physical one-arm amplitude, not a tilted connection prior. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory Function PeriodicPlateau KiwiLean.R398.Arm
open scoped ENNReal Topology

theorem literal_positive_two_site_calibration {c:ℝ}(hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (published:CamiaPlaneConnectionLaw)(v:Fin 2→ℝ×ℝ)(inj:Injective v):
    ∃b>0,Tendsto (fun R:ℝ=>let u:=latticeFloorSite R ∘ v
        R^(2*armExponent)*(siteLaw critical).real (planeRoot (u 0) u)) atTop (𝓝 b):=by
  let z:=equilateralCoordinates ∘ v
  let u:=fun η:ℝ=>latticeFloorSite η⁻¹ ∘ v
  obtain ⟨P,Pp,A⟩:=published 0 z (equilateralCoordinates_injective.comp inj)
  have sites (i:Fin 2):Tendsto (fun η:ℝ=>η • equilateral (u η i)) (𝓝[>]0) (𝓝 (z i)):=by
    simpa only [u,z,Function.comp_def,scaledEquilateral,inv_inv] using
      (tendsto_scaledEquilateral_floor (v i)).comp (tendsto_inv_nhdsGT_zero (𝕜:=ℝ))
  have raw:=(A u sites).comp (tendsto_inv_atTop_nhdsGT_zero (𝕜:=ℝ))
  have B:Tendsto (fun R:ℝ=>(siteLaw critical).real (planeRoot (latticeFloorSite R (v 0)) (latticeFloorSite R ∘ v))/(camiaArmFactor R)^2) atTop (𝓝 P):=by
    refine raw.congr ?_
    intro R
    change (siteLaw critical).real (camiaConnected 0 (u R⁻¹))/((siteLaw critical).real (camiaCircleArm (R⁻¹)⁻¹))^(0+2)=_
    simp only [u,inv_inv,Nat.zero_add]
    rfl
  have C:=camia_hex_disk_prefactor disk
  refine ⟨c^2*P,mul_pos (sq_pos_of_pos hc) Pp,((C.pow 2).mul B).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),C.eventually (Ioi_mem_nhds hc)] with R Rp pos
  change 0<R^armExponent*camiaArmFactor R at pos
  have arm:camiaArmFactor R≠0:=fun eq=>by rw [eq,mul_zero] at pos;exact pos.false
  have sqp:(R^armExponent)^2=R^(2*armExponent):=by rw [←Real.rpow_natCast,←Real.rpow_mul Rp.le];push_cast;ring
  change (R^armExponent*camiaArmFactor R)^2*((siteLaw critical).real _/(camiaArmFactor R)^2)=_
  rw [mul_pow,sqp]
  field_simp [arm]
  rfl

#print axioms literal_positive_two_site_calibration
end KiwiLean.R404.Triangular.RecordCross
