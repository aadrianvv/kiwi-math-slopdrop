import KiwiLean.R404.Dec23SignedAreaSelector
import KiwiLean.R398.Dec23ElementaryTileGeometry
/-! Literal critical Garban--Pete--Schramm fixed-annulus area reading:
the cluster of the site in the inner observation tile touches the OUTER
CIRCLE by one of its original closed hexagons. No center-to-vertex rim
normalization is identified with a continuum boundary by convention. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open KiwiLean.R398.Arm.Transform.Stop.Peel.PrimitiveTile
open scoped ENNReal symmDiff Classical

def occupiedCircleGate (o:ℂ)(B:ℝ)(ω:Config)(z:Site):Prop:=
  ∃s:Site,Walk (openSites ω) z s ∧ ∃w∈tile s,dist w o=B

private theorem tile_before_circle {o:ℂ}{s:Site}{p:ℂ}{B:ℝ}(pT:p∈tile s)
    (lo:dist p o≤B)(miss:¬∃t∈tile s,dist t o=B):∀z∈tile s,dist z o<B:=by
  intro z zT
  by_contra! h
  have iv:=(tile_convex s).isPreconnected.intermediate_value pT zT
    (continuous_id.dist (continuous_const:Continuous (fun _:ℂ=>o))).continuousOn
  exact miss (iv ⟨lo,h⟩)

theorem tile_walk_hits_physical_circle {o:ℂ}{B:ℝ}{z y:Site}{U:Set Site}
    (near:dist (center z) o≤B)(far:B≤dist (center y) o)(walk:Walk U z y):
    ∃s:Site,Walk U z s ∧ ∃w∈tile s,dist w o=B:=by
  by_contra no
  have before (u:Site)(P:Walk U z u):∀w∈tile u,dist w o<B:=by
    obtain ⟨mem,path⟩:=P
    induction path with
    | refl => exact tile_before_circle (center_tile _) near (fun bad=>no ⟨z,Walk.refl mem,bad⟩)
    | @tail a b prev edge ih =>
      have shared:=middle_tile edge.1
      have shared':middle a b∈tile b:=by
        rw [show middle a b=middle b a by unfold middle;rw [add_comm]]
        exact middle_tile (adjacent_symm edge.1)
      exact tile_before_circle shared' (ih _ shared).le
        (fun bad=>no ⟨b,⟨mem,prev.tail edge⟩,bad⟩)
  exact far.not_gt (before y walk (center y) (center_tile y))

theorem gps_circle_gate_between_exact_flags (o:ℂ){B:ℝ}(big:8≤B){z:Site}(central:dist (center z) o≤B/16)
    (p:Icc (0:ℝ) 1)(v:ArmLabels):
    (v∈siteArmFlag p (3*B/2) z→ occupiedCircleGate o B (shortcutThresholdConfig p v) z) ∧
    (occupiedCircleGate o B (shortcutThresholdConfig p v) z→v∈siteArmFlag p ((3*B/2)/2) z):=by
  constructor
  · intro flag
    have B0:0<3*B/2:=by linarith only [big]
    have room:cellBuffer univ z (3*B/2):=fun _ _=>mem_univ _
    obtain ⟨y,path,far⟩:=flag_has_frame_path B0 room flag
    rw [←center_dist] at far
    have d:=dist_triangle (center z) o (center y)
    rw [dist_comm o (center y)] at d
    exact tile_walk_hits_physical_circle (by linarith only [central,big]) (by linarith only [d,far,central,big]) (path.mono inter_subset_left)
  · rintro ⟨y,path,w,wt,hit⟩
    apply flag_of_path_to_distance path
    rw [←center_dist]
    have d:=dist_triangle w (center y) o
    have u:=dist_triangle (center y) (center z) o
    rw [dist_comm (center y) (center z)] at u
    linarith only [d,u,central,hit,tile_bound wt,big]

#print axioms tile_walk_hits_physical_circle
#print axioms gps_circle_gate_between_exact_flags
end KiwiLean.R404.Triangular.RecordCross
end
