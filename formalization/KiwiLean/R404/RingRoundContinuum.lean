import KiwiLean.R404.RingIntrinsicPaint
import KiwiLean.R398.PeelTileClosure

/-! # The common round patch as an actual compact continuum

This description fills every hexagon meeting the continuum rather
than discarding hexagons whose centers lie just outside. The region
is independent of the chart and genuinely connected. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Metric KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel

def roundRegion {V : Set Site} (D : DiskMap V) (s : ℝ) :=
  {z : ℂ | z ∈ closure (tileRegion V) ∧ ‖D.project z‖ ≤ 10*s}

def roundTiles {V : Set Site} (D : DiskMap V) (s : ℝ) :=
  {x : Site | ∃ z ∈ roundRegion D s, z ∈ tile x}

theorem roundRegion_eq_map {V : Set Site} (D : DiskMap V) {s : ℝ} (small : 10*s ≤ 1) :
    roundRegion D s = D.map '' (closedBall 0 (10*s)) := by
  ext z
  constructor
  · rintro ⟨cl,h⟩
    exact ⟨D.project z,mem_closedBall_zero_iff.mpr h,D.right cl⟩
  rintro ⟨w,hw,rfl⟩
  have within := (closedBall_subset_closedBall small) hw
  change _ ∧ ‖D.project (D.map w)‖ ≤ 10*s
  rw [D.left within]
  exact ⟨D.map_closure within,mem_closedBall_zero_iff.mp hw⟩

theorem roundRegion_preconnected {V : Set Site} (D : DiskMap V) {s : ℝ} (small : 10*s ≤ 1) :
    IsPreconnected (roundRegion D s) := by
  rw [roundRegion_eq_map D small]
  have c : ContinuousOn D.map (closedBall 0 1) := by
    simpa only [closure_ball (0:ℂ) one_ne_zero] using D.regular.2
  exact (convex_closedBall _ _).isPreconnected.image _ (c.mono (closedBall_subset_closedBall small))

theorem roundRegion_interior {V : Set Site} (D : DiskMap V) {s : ℝ} (small : 10*s < 1) :
    roundRegion D s ⊆ tileRegion V := by
  rw [roundRegion_eq_map D small.le]
  rintro _ ⟨w,h,rfl⟩
  exact D.into (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp h).trans_lt small))

theorem roundTiles_sub {V : Set Site} (D : DiskMap V) {s : ℝ} (small : 10*s < 1) :
    roundTiles D s ⊆ V := by
  rintro x ⟨z,h,t⟩
  by_contra outside
  exact (tile_outside outside t) (roundRegion_interior D small h)

theorem roundTiles_eq {V : Set Site} (D E : DiskMap V) (s : ℝ) : roundTiles D s = roundTiles E s := by
  have eq : roundRegion D s = roundRegion E s := by
    ext z
    constructor
    · rintro ⟨cl,h⟩
      exact ⟨cl,(project_radius_eq D E cl).ge.trans h⟩
    · rintro ⟨cl,h⟩
      exact ⟨cl,(project_radius_eq E D cl).ge.trans h⟩
  unfold roundTiles
  rw [eq]

#print axioms roundRegion_preconnected
#print axioms roundTiles_sub
#print axioms roundTiles_eq
end KiwiLean.R404.Triangular.PivotalAngle

