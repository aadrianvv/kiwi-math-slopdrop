import KiwiLean.R404.RingRoughFixedSharp
import KiwiLean.R404.RingDiskMarks

/-! Transfer the actual corner tags to all sufficiently large comparison
boards while preserving the original orientation and angular mass. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle.Amplitude
open Set Filter MeasureTheory Metric Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

theorem replica_tags {V : Set Site} (D : Pointed V) {z : Triple}
    (tag : Tagged D z) (away : Apart z) {τ d : ℝ} (tp : 0 < τ) (dp : 0 < d) :
    ∀ᶠ M : ℝ in atTop, ∀ {U : Set Site}, Domain U → M ≤ radius U → ∀ J : DiskMap U,
      ∃ (E : Pointed U) (t : Triple), E.toDiskMap = J ∧ Corner (E.edge 0) ∧ Tagged E t ∧
        dist D.d E.d ≤ d ∧ ‖z-t‖ ≤ d ∧ mass 1 z - τ/4 ≤ mass 1 t := by
  let g := min (min (z 0) (z 1-z 0)) (min (z 2-z 1) (2*π-z 2))
  have gp : 0 < g := lt_min (lt_min (tag.range 0).1 (sub_pos.mpr tag.first))
    (lt_min (sub_pos.mpr tag.next) (sub_pos.mpr (tag.range 2).2))
  obtain ⟨η,ep,price⟩ := Metric.continuousAt_iff.mp (mass_cont away)
    (τ/4) (by positivity)
  have lim : Tendsto (fun u : ℝ => tileConstant*u^(-holder)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop holder_pos).const_mul tileConstant
  obtain ⟨L,mesh⟩ := eventually_atTop.mp (lim.eventually_lt_const
    (show 0 < min (g/8) (min (η/2) (d/2)) by positivity))
  filter_upwards [eventually_ge_atTop L] with M big
  intro U dom lower J
  let P : Pointed U := ⟨J,D.d,D.unit⟩
  obtain ⟨u,_,corner,x,vx,hx,h0⟩ := P.corner_near dom 0
  let E := P.repoint u
  have tip : Corner (E.edge 0) := by unfold E; rwa [P.repoint_edge,add_zero]
  let r := tileConstant*(radius U)^(-holder)
  have rp : 0 < r := mul_pos tileConstant_pos (Real.rpow_pos_of_pos J.pos _)
  have small : r < min (g/8) (min (η/2) (d/2)) := mesh _ (big.trans lower)
  obtain ⟨fine,tiny⟩ := lt_min_iff.mp small
  obtain ⟨a,b⟩ := lt_min_iff.mp tiny
  have rot : dist D.d E.d ≤ r := by
    have e := J.power_mesh x vx _ h0 _ hx
    change dist (P.project (P.edge 0)) (P.project (P.edge u)) ≤ r at e
    rw [P.edge_project,P.edge_project,Boundary.formula 0] at e
    change dist P.d (P.d * Boundary.direction u) ≤ r
    simpa only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one] using e
  obtain ⟨t,tags,_,err⟩ := E.tagged_mesh_approx dom rp J.power_mesh
    (show 8*r < g by linarith only [fine])
    ((min_le_left ..).trans (min_le_left ..)) ((min_le_left ..).trans (min_le_right ..))
    ((min_le_right ..).trans (min_le_left ..)) ((min_le_right ..).trans (min_le_right ..))
  have near : dist t z < η := by rw [dist_eq_norm]; linarith only [err,a]
  have change := price near
  rw [Real.dist_eq,abs_lt] at change
  refine ⟨E,t,rfl,tip,tags,by linarith only [rot,b,dp],?_,by linarith only [change.1]⟩
  rw [norm_sub_rev]
  linarith only [err,b]

#print axioms replica_tags
end KiwiLean.R404.Triangular.PivotalAngle.Amplitude
