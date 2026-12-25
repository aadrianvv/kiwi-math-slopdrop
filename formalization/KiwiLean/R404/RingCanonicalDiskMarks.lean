import KiwiLean.R404.RingDiskMarks
import KiwiLean.R404.RingDiskScale
import KiwiLean.R398.PeelScenePower

/-! # Genuine boundary vertices on canonical round comparison boards

A prescribed triple may approach a collision, but is fixed before the
comparison mesh is refined. The marked sides are actual hexagonal sides
of the lattice disk, not auxiliary continuum angles. The conformal
radius differs from its requested value by at most three units. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Filter Metric Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

theorem canonical_disk_marks (charts : DomainCharts) (b : Triple) {g α : ℝ}
    (gp : 0 < g) (f : g ≤ b 0) (o : g ≤ b 1-b 0) (t : g ≤ b 2-b 1) (l : g ≤ 2*π-b 2)
    (one : 1 ≤ α) (two : α < 2) :
    ∀ᶠ M : ℝ in atTop, let V := disk (α*M+2);
      M ≤ radius V ∧ radius V < 2*M ∧ α*M+1 ≤ radius V ∧ radius V ≤ α*M+3 ∧
      ∃ (_dom : Domain V) (D : Pointed V) (a : Triple), Corner (D.edge 0) ∧ Tagged D a ∧
        D.Pins a b ∧ ‖a-b‖ ≤ 2*(tileConstant*(radius V)^(-holder)) := by
  have vanish : Tendsto (fun u : ℝ => tileConstant*u^(-holder)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop holder_pos).const_mul tileConstant
  obtain ⟨L,fin⟩ := eventually_atTop.mp (vanish.eventually_lt_const (div_pos gp (by norm_num : (0:ℝ)<8)))
  filter_upwards [RingTransfer.disk_scale_bounds one two,eventually_ge_atTop L] with M h big
  obtain ⟨dom,lo,hi,ml,mh⟩ := h
  let V := disk (α*M+2)
  obtain ⟨J⟩ := charts V dom
  let P : Pointed V := ⟨J,1,norm_one⟩
  obtain ⟨u,_,corner,_⟩ := P.corner_near dom 0
  let D := P.repoint u
  have tip : Corner (D.edge 0) := by unfold D;rwa [P.repoint_edge,add_zero]
  let r := tileConstant*(radius V)^(-holder)
  have rp : 0 < r := mul_pos tileConstant_pos (rpow_pos_of_pos J.pos _)
  have sm : 8*r < g := by
    have e := fin (radius V) (big.trans lo)
    change r < g/8 at e
    linarith only [e]
  obtain ⟨a,tag,pins,err⟩ := D.tagged_mesh_approx dom rp J.power_mesh sm f o t l
  exact ⟨lo,hi,ml,mh,dom,D,a,tip,tag,pins,err⟩

#print axioms canonical_disk_marks
end KiwiLean.R404.Triangular.PivotalAngle
