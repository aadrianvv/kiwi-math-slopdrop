import KiwiLean.R404.Dec24GPSOffsetCoefficient
import KiwiLean.R404.Dec24GPSOffsetArmProfile
import KiwiLean.R398.WiredMarginals

/-! No fitted prefactor, even for moving vertices inside a block. As
the reference collar becomes wide compared with its tile, the ratio
of every conditional site weight to the central weight tends to one.
The normalization by the macroscopic crossing probability cancels
*exactly*, whether or not a limit for it has already been constructed. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set Filter Real Metric MeasureTheory ProbabilityTheory KiwiLean.R404.Triangular KiwiLean.R398.Arm
open KiwiLean.R404.Triangular.RecordCross
open scoped ENNReal Topology

private theorem offset_carrier (z : Site) (r : ℝ) :
    (fun s : Site=>z+s) ⁻¹' disk r=gpsCenterDisk (center (-z)) r:=by
  ext s
  change euclideanRadius (z+s)≤r ↔ dist (center s) (center (-z))≤r
  rw [gps_center_distance,show s- -z=z+s by abel]

theorem flat_block_coefficient {a η : ℝ} (ap : 0<a) (ep : 0<η) (sup : UniformPrefactor a η)
    (r s : ℕ→ℝ) (z : ℕ→Site) (rp : ∀j,0<r j) (grow : Tendsto r atTop atTop)
    (pos : ∀j,0≤s j) (member : ∀j,z j∈disk (r j))
    (near : ∀j,euclideanRadius (z j)≤s j)
    (flat : Tendsto (fun j=>euclideanRadius (z j)/r j) atTop (𝓝 0)) :
    Tendsto (fun j=>
      (reachLaw (disk (r j)) (s j)).real (occupiedSites (disk (r j)) {z j}) /
      (reachLaw (disk (r j)) (s j)).real (occupiedSites (disk (r j)) {0})) atTop (𝓝 1) := by
  let A:=fun j (v:Site)=>armProb (gpsCenterDisk (center (-v)) (r j))
  let t:=crad (ball (0:ℂ) 1)
  have hc : ‖(0:ℂ)‖<1:=by norm_num
  have tpos : 0<t:=(show (0:ℝ)<1 by norm_num).trans_le ((crad_bounds (R:=1) (r:=1) (by norm_num)
    (Set.Subset.rfl : ball (0:ℂ) 1⊆ball (0:ℂ) 1) Metric.ball_subset_closedBall).1)
  have orig (j) (v:Site) (mem:v∈disk (r j)):0∈gpsCenterDisk (center (-v)) (r j):=by
    rw [←offset_carrier]
    change v+0∈disk (r j)
    simpa only [add_zero] using mem
  have conv (v : ℕ→Site) (inV : ∀j,v j∈disk (r j))
      (fv : Tendsto (fun j=>euclideanRadius (v j)/r j) atTop (𝓝 0)) :
      Tendsto (fun j=>(r j)^armExponent*A j (v j)) atTop (𝓝 (a/t^armExponent)):=by
    apply offset_arm_profile ep sup hc r (fun j=>-v j) rp grow (fun j=>orig j _ (inV j))
    apply fv.congr
    intro j
    rw [mul_zero,dist_zero_left,center_norm]
    have e : euclideanRadius (-v j)=euclideanRadius (v j):=by
      have E:=gps_center_distance (0:Site) (v j)
      rw [zero_sub,show center 0=0 from norm_eq_zero.mp ((center_norm 0).trans euclideanRadius_zero),dist_zero_left,center_norm] at E
      exact E.symm
    rw [e]
  have v0 (j): (0:Site)∈disk (r j):=disk_zero (rp j).le
  have fixed:=conv (fun _=>0) v0 (by simpa only [euclideanRadius_zero,zero_div] using
    (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop)))
  have lim:=(conv z member flat).div fixed (div_pos ap (Real.rpow_pos_of_pos tpos _)).ne'
  rw [div_self (div_pos ap (Real.rpow_pos_of_pos tpos _)).ne'] at lim
  refine lim.congr (fun j=>?_ )
  rw [reference_fraction (disk_finite _) (member j) (near j),
    reference_fraction (disk_finite _) (v0 j) ((euclideanRadius_zero).le.trans (pos j)),
    offset_carrier,offset_carrier]
  have sp:0<(siteLaw critical).real (reach (disk (r j)) (s j)):=reach_pos (disk_domain (rp j).le) (pos j)
  dsimp only [A,Pi.div_apply]
  field_simp [(Real.rpow_pos_of_pos (rp j) armExponent).ne',sp.ne']

#print axioms flat_block_coefficient
end KiwiLean.R404.GPSOccupation
end
