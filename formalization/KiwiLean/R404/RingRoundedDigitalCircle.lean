import KiwiLean.R404.RingCanonicalDiskRim
import KiwiLean.R398.TileBounds
import Mathlib.Topology.MetricSpace.HausdorffDistance
/-! Genuine Euclidean geometry of the chosen DGLZ rims: every boundary
point lies in the prescribed width-two annulus; conversely EVERY ray meets the
same boundary in this annulus. No radial convexity or Jordan-curve shortcut. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Clock
open Set Metric KiwiLean.R398.Arm
def actualRoundedRim (r:ℝ):Set ℂ:=frontier (tileRegion (roundedDisk r))
theorem bounds_of_rounded_rim {r:ℝ}(big:2<r):
 ball (0:ℂ) (r-2) ⊆ tileRegion (roundedDisk r) ∧
 tileRegion (roundedDisk r) ⊆ closedBall (0:ℂ) r :=by
 have p:0≤r-1:=by linarith
 simpa only [roundedDisk,max_eq_right p,show r-1-1=r-2 by ring,sub_add_cancel] using
   And.intro (disk_inner (r-1)) (disk_outer (r-1))
theorem genuine_rounded_rim_band {r:ℝ}(big:2<r){z:ℂ}(hz:z∈actualRoundedRim r):r-2≤‖z‖ ∧ ‖z‖≤r:=by
 obtain ⟨inc,out⟩:=bounds_of_rounded_rim big
 have closedR:=closure_minimal out isClosed_closedBall
 have up:=closedR (frontier_subset_closure hz)
 have oi:IsOpen (tileRegion (roundedDisk r)):=isOpen_interior
 have notin:z∉tileRegion (roundedDisk r):=by
   intro yes
   exact hz.2 (oi.interior_eq.symm ▸ yes)
 have miss:z∉ball (0:ℂ) (r-2):=fun h=>notin (inc h)
 simpa only [mem_closedBall,mem_ball,dist_zero_right,not_lt] using And.intro miss up
theorem every_ray_hits_rounded_rim {r:ℝ}(big:2<r)(u:ℂ)(hu:‖u‖=1):
    ∃t:ℝ,0≤t ∧ t • u∈actualRoundedRim r ∧ r-2≤t ∧ t≤r:=by
 let f:ℝ→ℂ:=fun t=>|t| • u
 let A:=tileRegion (roundedDisk r)
 have cf:Continuous f:=by dsimp only [f]; fun_prop
 obtain ⟨inc,out⟩:=bounds_of_rounded_rim big
 have hit:(f ⁻¹' A).Nonempty:=by
   refine ⟨0,inc ?_⟩
   simpa only [f,abs_zero,zero_smul,mem_ball,dist_zero_right,norm_zero] using sub_pos.mpr big
 have off:(f ⁻¹' A)≠univ:=by
   intro all
   have m:r+1∈f ⁻¹' A:=all.symm ▸ mem_univ _
   have bd:=out m
   rw [mem_closedBall,dist_zero_right] at bd
   have rp:0≤r+1:=by linarith
   have normf:‖f (r+1)‖=r+1:=by simp only [f,norm_smul,Real.norm_eq_abs,abs_of_nonneg rp,hu,mul_one]
   linarith only [normf,bd]
 obtain ⟨s,hs⟩:=nonempty_frontier_iff.mpr ⟨hit,off⟩
 have frontier:f s∈actualRoundedRim r:=cf.frontier_preimage_subset A hs
 have level:‖f s‖=|s|:=by simp only [f,norm_smul,Real.norm_eq_abs,abs_abs,hu,mul_one]
 exact ⟨|s|,abs_nonneg _,frontier,level ▸ genuine_rounded_rim_band big frontier⟩
#print axioms genuine_rounded_rim_band
#print axioms every_ray_hits_rounded_rim
end KiwiLean.R404.Triangular.Clock
