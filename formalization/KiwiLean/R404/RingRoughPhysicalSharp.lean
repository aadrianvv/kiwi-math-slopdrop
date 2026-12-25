import KiwiLean.R404.RingRoughChartRoom
import KiwiLean.R404.RingRoughChartReplica
import KiwiLean.R404.RingRoughReplicaTags

/-! # From fixed physical path probabilities to the ranked disk amplitude

The geometric replication condition is discharged for every source
quad, including the lower endpoint of the size window. The remaining
probability hypothesis uses only ordinary paths in fixed finite unions
of open disks, with the central square and actual ring conditioning.
No uniform limit over shapes is assumed. -/

noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle.Amplitude
open Set Filter MeasureTheory Metric Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.RingTransfer
open scoped Topology

theorem physical_replicas (charts : DomainCharts) {τ d w ε : ℝ} (tp : 0 < τ)
    (dp : 0 < d) (dw : 8*d ≤ w) (ep : 0 < ε) : PanelReplicas τ d w ε := by
  refine ⟨2*coreBound (1-d),panelMargin d,panel_margin_pos dp,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with N np
  intro Q win _
  have apart := marked_apart win.1
  obtain ⟨⟨V,dom,D,z,_,tag,rfl⟩,size,upper⟩ := win
  have move := chart_replica charts dom D.toDiskMap np size upper dp ep
  have marks := replica_tags D tag apart tp dp
  filter_upwards [move,marks,eventually_gt_atTop (0:ℝ)] with M replica fresh mp
  obtain ⟨U,rng,lo,hi,scale,J,near⟩ := replica
  obtain ⟨E,t,rfl,corner,tags,axis,offset,price⟩ := fresh rng lo J
  refine ⟨E.quad rng t,⟨⟨U,rng,E,t,corner,tags,rfl⟩,lo,hi⟩,price,
    V,U,dom,rng,D,E,z,t,rfl,rfl,scale,
    panel_in_box E t w dp mp hi.le,panel_in_box D z w dp np upper.le,?_,
    chart_panel_room D E dp dw mp lo near axis offset tags⟩
  refine chart_panel_room E D dp dw np size ?_ ((dist_comm ..).trans_le axis)
    ((norm_sub_rev ..).trans_le offset) tag
  intro v hv
  exact (dist_comm ..).trans_le (near v hv)

theorem physical_replication (charts : DomainCharts) : PhysicalReplication := by
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with τ tp
  exact fun _ ep => ⟨1,one_pos,fun _ _ dp dw _ => physical_replicas charts tp dp dw ep⟩

theorem stable_of_fixed_panels (charts : DomainCharts) {ρ : ℝ} (rp : 0 < ρ)
    (rs : ρ ≤ 1/10000) (tests : FixedPhysicalTransfer ρ) : Stable (ringExperiment ρ) :=
  stable_of_positive_rings charts rp rs (positive_of_physical (physical_replication charts) tests)

theorem sharp_of_fixed_panels (charts : DomainCharts) {ρ : ℝ} (rp : 0 < ρ)
    (rs : ρ ≤ 1/10000) (tests : FixedPhysicalTransfer ρ) :
    ∃ c : ℝ, 0 < c ∧ Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) c :=
  sharp_of_fixed_physical charts rp rs (physical_replication charts) tests

#print axioms physical_replicas
#print axioms stable_of_fixed_panels
#print axioms sharp_of_fixed_panels
end KiwiLean.R404.Triangular.PivotalAngle.Amplitude
