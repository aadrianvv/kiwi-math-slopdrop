import KiwiLean.R404.Dec23SingleHexDiskClock
import KiwiLean.R398.ArmDisk
import KiwiLean.R398.TileBounds
/-! Global center-mask inclusions follow from the literal bounded-error
boundary rule for DGLZ's discrete circles; they are not an extra
choice of compatible inner and outer disk probabilities. -/
noncomputable section
open Real Set Function Relation MeasureTheory Filter
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.PhysicalArm
open KiwiLean.R398.Arm

/-- Only boundary contacts are controlled, as in DGLZ §2.2. The
boundary of a finite hexagonal region is made of its interfaces with
neighboring exterior hexagons. Distances are in the true embedding. -/
structure FacedCircles (D:ℝ→Set Site) (b:ℝ) : Prop where
  nonnegative:0≤b
  finite:∀r:ℝ,1≤r → (D r).Finite
  centerIn:∀r:ℝ,1≤r → (0:Site)∈D r
  collar:∀r:ℝ,1≤r → ∀x∈D r,∀y∉D r,adjacent x y →
    ∃z:ℂ,z∈tile x ∧ z∈tile y ∧ |‖z‖-r|≤b

private theorem close_radius {s:Site} {z:ℂ} (h:z∈tile s) :
    |‖z‖-euclideanRadius s|≤1 := by
  rw [←center_norm]
  exact (abs_norm_sub_norm_le z (center s)).trans (by simpa only [dist_eq_norm] using tile_bound h)

theorem masks_of_faced_circles {D:ℝ→Set Site} {b:ℝ} (rim:FacedCircles D b) :
    DiskMasks D (b+2) := by
  refine ⟨by linarith only [rim.nonnegative],?_,?_⟩
  · intro r hr x near
    let a:=euclideanRadius x
    have ap:0≤a:=norm_nonneg _
    have w:=disk_walk ap (x:=x) (show x∈disk a by change euclideanRadius x≤euclideanRadius x;exact le_rfl)
    rcases w.stay_or_first_exit (rim.centerIn r hr) with stays|⟨u,v,cut,edge,_,out⟩
    · exact stays.target_mem.2
    · have uu:euclideanRadius u≤euclideanRadius x:=cut.target_mem.1
      obtain ⟨z,zu,_,gap⟩:=rim.collar _ hr _ cut.target_mem.2 _ out edge
      have rad:‖z‖-euclideanRadius u≤1:=(abs_le.mp (close_radius zu)).2
      have left: -b≤‖z‖-r:=(abs_le.mp gap).1
      linarith only [uu,rad,left,near]
  · intro r hr x inD
    let F:Finset Site:=(rim.finite r hr).toFinset
    have belongs(z:Site):z∈F↔z∈D r:= (rim.finite r hr).mem_toFinset
    obtain ⟨u,hu,high⟩:=Finset.exists_max_image F euclideanRadius ⟨x,(belongs x).mpr inD⟩
    obtain ⟨v,edge,up⟩:=outward u
    have out:v∉D r:=fun hv=>up.not_ge (high _ ((belongs v).mpr hv))
    obtain ⟨z,zu,_,gap⟩:=rim.collar _ hr _ ((belongs u).mp hu) _ out edge
    have left := (abs_le.mp (close_radius zu)).1
    have right := (abs_le.mp gap).2
    have mx:=high x ((belongs x).mpr inD)
    linarith only [left,right,mx]

theorem disk_clock_of_faced_circles {D:ℝ→Set Site} {b d:ℝ}
    (rim:FacedCircles D b) (dp:0<d)
    (law:Clock.Sharp (fun r=>(siteLaw critical).real (alternatingFaces (D r))) d) :
    Clock.DiskInput Clock.diskExit 0 d :=
  disk_input_of_DGLZ (masks_of_faced_circles rim) dp law

#print axioms masks_of_faced_circles
#print axioms disk_clock_of_faced_circles
end KiwiLean.R404.Triangular.PhysicalArm
