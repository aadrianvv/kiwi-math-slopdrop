import KiwiLean.R404.RingUniformLatticeMarks
import KiwiLean.R404.PivotalPhysical
/-! # One target mesh works for all allowable profiles, including both size endpoints -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Filter Metric Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

theorem uniform_rounded_replicas (charts : DomainCharts) {g : ℝ} (gp : 0 < g) :
    ∀ᶠ M : ℝ in atTop, ∀ b : Triple, g ≤ b 0 → g ≤ b 1-b 0 → g ≤ b 2-b 1 → g ≤ 2*π-b 2 →
    ∀ α : ℝ, 1 ≤ α → α ≤ 2 →
    ∃ E : Quad, MarkedQuad E ∧ E.sites = disk (RingTransfer.replicaRadius M α) ∧
      M ≤ radius E.sites ∧ radius E.sites < 2*M ∧ |radius E.sites-α*M| ≤ 3 ∧
      ‖E.offsets-b‖ ≤ 2*(tileConstant*(radius E.sites)^(-holder)) := by
  filter_upwards [uniform_disk_profiles charts gp] with M pick
  intro b f o t l α one two
  obtain ⟨lo,mh,fit,dom,D,a,tip,tag,_,err⟩ := pick b f o t l α one two
  exact ⟨D.quad dom a,⟨_,dom,D,a,tip,tag,rfl⟩,rfl,lo,mh,fit,err⟩

#print axioms uniform_rounded_replicas
end KiwiLean.R404.Triangular.PivotalAngle
