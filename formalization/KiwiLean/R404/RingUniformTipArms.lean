import KiwiLean.R404.RingBankEndpointTrim
import KiwiLean.R404.RingTipScales
import KiwiLean.R398.PeelScenePower
/-! # Real critical lattice arms from an arbitrary marked boundary tip

The desired exit radius b can be arbitrarily small. This is necessary
when the distinct marks have a small but fixed positive separation.
Neither a regular boundary nor fixed domain or marks is assumed. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Filter MeasureTheory Metric Real Cardy Boundary KiwiLean.R404.Triangular
open scoped Topology

theorem tipDist_mesh {V : Set Site} (D : Pointed V) (t : ℝ) :
    MeshBound V (D.tipDist t) (2*localError tileConstant holder V) := by
  intro x hx y hy adj
  apply (abs_dist_sub_le _ _ _).trans
  have one := D.toDiskMap.power_mesh x hx (middle x y) (middle_tile adj) (center x) (center_tile _)
  have two := D.toDiskMap.power_mesh y hy (center y) (center_tile _) (middle x y)
    (by rw [middle_swap]; exact middle_tile (adjacent_symm adj))
  rw [D.relative_dist]
  exact (dist_triangle _ (D.project (middle x y)) _).trans (by
    unfold localError
    linarith only [one,two])

theorem tip_dist_eq (D : Pointed V) (t : ℝ) : D.tipDist t = (D.repoint t).coord := by
  ext x
  rw [tipDist,← D.relative_edge t,D.relative_dist,D.edge_project]
  rfl

theorem small_tip_arms (rings : RingGap) {b ep : ℝ} (bp : 0<b) (b1 : b≤1/100)
    (pos : 0<ep) : ∃ h M : ℝ, 0<h ∧ ∀ {V : Set Site}, Domain V → M≤radius V →
      ∀ (D : Pointed V) (t : ℝ), (siteLaw critical).real (arm V (D.tipDist t) h b) < ep := by
  obtain ⟨A,β,L,p,_ap,beta,pp,p1,gap⟩ := rings
  obtain ⟨n,H,M,hp,fits,pow,LM,large⟩ := KiwiLean.R404.RingTransfer.boundary_arm_scales
    (A:=A) (C:=tileConstant) (L:=L) pp.le p1 bp pos beta holder_pos
  refine ⟨H/2,M,half_pos hp,?_⟩
  intro V dom hi D t
  obtain ⟨price,mesh⟩ := large (radius V) hi
  refine (arm_geometric dom.1 (D.tipDist_mesh t) hp mesh le_rfl pp.le ?_ n fits).trans_lt pow
  intro r hr hr'
  rw [tip_dist_eq]
  exact gap V dom (D.repoint t) (LM.trans hi) r (price.trans hr) (hr'.trans b1)

#print axioms small_tip_arms
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
