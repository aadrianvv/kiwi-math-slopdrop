import KiwiLean.R404.RingUniformDiskScale
import KiwiLean.R404.RingCanonicalDiskMarks
/-! # One target mesh works for all allowable profiles, including both size endpoints -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Filter Metric Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

theorem uniform_disk_profiles (charts : DomainCharts) {g : ℝ} (gp : 0 < g) :
    ∀ᶠ M : ℝ in atTop, ∀ b : Triple, g ≤ b 0 → g ≤ b 1-b 0 → g ≤ b 2-b 1 → g ≤ 2*π-b 2 →
    ∀ α : ℝ, 1 ≤ α → α ≤ 2 →
    let V := disk (RingTransfer.replicaRadius M α);
    M ≤ radius V ∧ radius V < 2*M ∧ |radius V-α*M| ≤ 3 ∧
      ∃ (_dom : Domain V) (D : Pointed V) (a : Triple), Corner (D.edge 0) ∧ Tagged D a ∧
        D.Pins a b ∧ ‖a-b‖ ≤ 2*(tileConstant*(radius V)^(-holder)) := by
  have vanish : Tendsto (fun u : ℝ => tileConstant*u^(-holder)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop holder_pos).const_mul tileConstant
  obtain ⟨L,fin⟩ := eventually_atTop.mp (vanish.eventually_lt_const (div_pos gp (by norm_num : (0:ℝ)<8)))
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_ge_atTop L] with M big hi
  intro b f o t l α one two
  obtain ⟨dom,lo,mh,fit⟩ := RingTransfer.uniform_disk_scale big one two
  let V := disk (RingTransfer.replicaRadius M α)
  obtain ⟨J⟩ := charts V dom
  let P : Pointed V := ⟨J,1,norm_one⟩
  obtain ⟨u,_,corner,_⟩ := P.corner_near dom 0
  let D := P.repoint u
  have tip : Corner (D.edge 0) := by unfold D;rwa [P.repoint_edge,add_zero]
  let r := tileConstant*(radius V)^(-holder)
  have rp : 0 < r := mul_pos tileConstant_pos (rpow_pos_of_pos J.pos _)
  have sm : 8*r < g := by
    have e := fin (radius V) (hi.trans lo)
    change r < g/8 at e
    linarith only [e]
  obtain ⟨a,tag,pins,err⟩ := D.tagged_mesh_approx dom rp J.power_mesh sm f o t l
  exact ⟨lo,mh,fit,dom,D,a,tip,tag,pins,err⟩

#print axioms uniform_disk_profiles
end KiwiLean.R404.Triangular.PivotalAngle
