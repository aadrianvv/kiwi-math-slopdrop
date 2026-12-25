import KiwiLean.R404.RingInteriorChordPacket
import KiwiLean.R404.RingLinearFarConnector
/-! An actual exposed-edge bank around any boundary mark away from the
chosen angular cut. Both buffer scales are linear, uniformly in the mark. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Real Metric Cardy Boundary KiwiLean.R404.Triangular
theorem exposed_at_buffered_mark {V:Set Site} (D:Pointed V) {θ e s H:ℝ}
    (mesh:D.Mesh e)(left:H≤θ)(right:θ≤2*π-H)(gap:2*(s+e)<H)
    {x y:Site}(vx:x∈V)(out:y∉V)(adj:adjacent x y)(near:D.tipDist θ x≤s):
    x∈D.openArcBank (θ-H) (θ+H):=by
  let t:=D.offset (middle x y)
  have ex:Exposed V x y:=⟨vx,out,adj⟩
  have mark:D.edge t∈tile x:=(D.edge_offset ex.mem).symm ▸ middle_tile adj
  have pay:dist (direction t) (D.relative (center x))≤e:=by
    rw [←D.relative_edge t,D.relative_dist];exact mesh x vx _ mark _ (center_tile _)
  have tip:dist (direction t) (direction θ)≤s+e:=(dist_triangle _ _ _).trans
    ((add_le_add pay near).trans_eq (add_comm _ _))
  have h:=angular_chord_in_same_packet (D.offset_pos _).le (D.offset_le _) left right gap tip
  refine ⟨y,ex,?_,?_⟩
  · linarith only [(abs_le.mp h).1,gap]
  linarith only [(abs_le.mp h).2,gap]
theorem true_near_connector_at {V:Set Site} (D:Pointed V)(t:ℝ){h e:ℝ}
    (hp:0≤h)(tiny:tileConstant*(radius V)^(-holder)≤e)
    {x:Site}(vx:x∈V)(close:D.tipDist t x≤h):
    ∃p y,Walk {i|i∈V ∧ D.tipDist t i≤h+e} x p ∧ adjacent p y ∧ y∉V:=by
  obtain ⟨p,vp,term⟩:=D.true_tile_at_angle t
  obtain ⟨y,ext,py⟩:=D.exposed_at_angle vp term
  exact ⟨p,y,(D.nearDock_contains hp tiny vp term vx close).symm,py,ext⟩
#print axioms exposed_at_buffered_mark
#print axioms true_near_connector_at
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
