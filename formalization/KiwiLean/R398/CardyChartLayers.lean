import KiwiLean.R398.CardyBoxPower
import KiwiLean.R398.HalfRingComplete
import KiwiLean.R398.CardyDiscrete

/-!
# Power decay for arms seen from an arbitrary boundary point

Repointing the disk chart leaves the lattice and the two colors
unchanged. All estimates are on genuine site paths, not events in
a scaling limit.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC

open KiwiLean.R404.Triangular MeasureTheory Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section


variable {V : Set Site}

def chartCoord (D : Pointed V) (t : ℝ) (x : Site) :=
  dist (D.relative (center x)) (direction t)

def chartArm (D : Pointed V) (t h : ℝ) :=
  arm V (chartCoord D t) (4*h) (1/100) ∪
    flipColors ⁻¹' arm V (chartCoord D t) (4*h) (1/100)

theorem chartCoord_eq (D : Pointed V) (t : ℝ) : chartCoord D t = (D.repoint t).coord := by
  ext x
  rw [chartCoord,← D.relative_edge t,D.relative_dist,D.edge_project]
  rfl

theorem chartCoord_mesh (D : Pointed V) (t : ℝ) :
    MeshBound V (chartCoord D t) (2*localError tileConstant holder V) := by
  intro x hx y hy e
  apply (abs_dist_sub_le _ _ _).trans
  have one := D.toDiskMap.power_mesh x hx (middle x y) (middle_tile e) (center x) (center_tile _)
  have two := D.toDiskMap.power_mesh y hy (center y) (center_tile _) (middle x y)
    (by rw [middle_swap];exact middle_tile (adjacent_symm e))
  rw [D.relative_dist]
  exact (dist_triangle _ (D.project (middle x y)) _).trans (by
    unfold localError
    linarith only [one,two])

theorem arm_measurable (fin : V.Finite) (ρ : Site → ℝ) (a b : ℝ) :
    MeasurableSet (arm V ρ a b) := by
  apply SiteLocal.measurableSet _ fin
  intro ω ν he
  have eq : openSites ω ∩ V = openSites ν ∩ V := by
    ext x
    exact ⟨fun h => ⟨(he x h.2).symm.trans h.1,h.2⟩,fun h => ⟨(he x h.2).trans h.1,h.2⟩⟩
  simp only [arm,mem_ofPred_eq,eq]

theorem chartArm_layers (dom : Domain V) (D : Pointed V) (t : ℝ)
    {h H p : ℝ} (pos : 0 < p) (gap : p < 1) (hp : 0 < H)
    (mesh : 4*localError tileConstant holder V ≤ H) (start : 8*h ≤ H)
    (blocked : Blocked V (D.repoint t).coord H (1/100) p) :
    (siteLaw critical).real (chartArm D t h) ≤
      2*(32^(layerExponent 32 p)*(H/(1/100))^(layerExponent 32 p)) := by
  apply (critical_either_color (arm_measurable dom.1 (chartCoord D t) (4*h) (1/100))).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rcases le_total H (1/100) with le|gt
  · obtain ⟨n,fits,decay⟩ := layer_span (by norm_num : (1:ℝ) < 32) pos gap hp le
    rw [← chartCoord_eq] at blocked
    exact (arm_geometric dom.1 (chartCoord_mesh D t) hp (by linarith only [mesh])
      (by linarith only [start]) pos.le blocked n fits).trans decay
  have xp := (layerExponent_pos (by norm_num : (1:ℝ) < 32) pos gap).le
  exact measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le
    (one_le_rpow (by norm_num) xp) (one_le_rpow ((one_le_div (by norm_num)).mpr gt) xp))

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC
