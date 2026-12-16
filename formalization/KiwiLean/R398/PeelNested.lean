import KiwiLean.R398.PeelTileLoss

/-!
# The actual transition map between two pointed disk charts

Use the old tip as angular origin on both sides. The derivative of
the rotated composite is the ratio of conformal radii; all regularity
and boundary bounds come directly from the two charts.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real Cardy Boundary
open scoped Topology
noncomputable section

structure Pointed (V : Set Site) extends DiskMap V where
  d : ℂ
  unit : ‖d‖ = 1

namespace Pointed

variable {V W : Set Site} (D : Pointed V) (E : Pointed W)

theorem nz : D.d ≠ 0 := norm_ne_zero_iff.mp (D.unit.trans_ne one_ne_zero)

def edge (a : ℝ) := D.map (D.d * direction a)

theorem closed (a : ℝ) : D.d * direction a ∈ closedBall (0:ℂ) 1 := by
  rw [mem_closedBall,dist_zero_right,norm_mul,D.unit,Boundary.unit,one_mul]

theorem edge_project (a : ℝ) : D.project (D.edge a) = D.d * direction a := D.left (D.closed a)

theorem edge_zero : D.edge 0 = D.map D.d := by rw [edge,at_zero,mul_one]

def relative (z : ℂ) := D.d⁻¹ * D.project z

theorem relative_dist (z w : ℂ) :
    dist (D.relative z) (D.relative w) = dist (D.project z) (D.project w) := by
  rw [relative,relative,dist_eq_norm,dist_eq_norm,← mul_sub,norm_mul,norm_inv,D.unit,inv_one,one_mul]

theorem relative_edge (a : ℝ) : D.relative (D.edge a) = direction a := by
  rw [relative,D.edge_project,inv_mul_cancel_left₀ D.nz]

def change (z : ℂ) := D.relative (E.map (D.d*z))

theorem rotate : MapsTo (fun z => D.d*z) (ball 0 1) (ball 0 1) := by
  intro z hz
  rw [mem_ball,dist_zero_right] at hz ⊢
  rwa [norm_mul,D.unit,one_mul]

theorem smooth (sub : W ⊆ V) : DiffContOnCl ℂ (D.change E) (ball 0 1) := by
  let f := fun z => D.d*z
  have df : Differentiable ℂ f := by unfold f;fun_prop
  have small : MapsTo (E.map ∘ f) (ball 0 1) (tileRegion V) :=
    fun _ hz => tileRegion_mono sub (E.into (D.rotate hz))
  have cf := E.regular.2.comp df.continuous.continuousOn
    (D.rotate.closure df.continuous)
  exact ⟨(D.back.1.comp (E.regular.1.comp df.differentiableOn D.rotate) small).const_mul D.d⁻¹,
    (D.back.2.comp cf (small.closure_of_continuousOn cf)).const_mul D.d⁻¹⟩

theorem change_zero : D.change E 0 = 0 := by
  simp [change,relative,E.zero,D.toDiskMap.back_zero]

theorem change_deriv : deriv (D.change E) 0 = ((radius W / radius V : ℝ):ℂ) := by
  have hm : HasDerivAt (fun z : ℂ => D.d*z) D.d 0 :=
    ((hasDerivAt_id' (0:ℂ)).const_mul D.d).congr_deriv (mul_one _)
  have he : HasDerivAt E.map (radius W : ℂ) (D.d*0) := by
    rw [mul_zero,← E.toDiskMap.deriv_map]
    exact E.toDiskMap.differentiable.hasDerivAt
  have hd : HasDerivAt D.project (radius V : ℂ)⁻¹ (E.map (D.d*0)) := by
    rw [mul_zero,E.zero,← D.toDiskMap.deriv_project]
    exact D.toDiskMap.back_differentiable.hasDerivAt
  have full := (hd.comp 0 (he.comp 0 hm)).const_mul D.d⁻¹
  refine full.deriv.trans ?_
  rw [Complex.ofReal_div,div_eq_mul_inv]
  calc
    _ = D.d⁻¹ * D.d * ((radius W : ℂ) * (radius V : ℂ)⁻¹) := by ring
    _ = _ := by rw [inv_mul_cancel₀ D.nz,one_mul]

theorem change_norm (t : ℝ) :
    ‖D.change E (direction t)‖ = ‖D.project (E.map (D.d*direction t))‖ := by
  rw [change,relative,norm_mul,norm_inv,D.unit,inv_one,one_mul]

theorem change_boundary (sub : W ⊆ V) (t : ℝ) : ‖D.change E (direction t)‖ ≤ 1 := by
  have le := D.toDiskMap.project_closure
    (closure_mono (tileRegion_mono sub) (E.toDiskMap.map_closure (D.closed t)))
  rwa [mem_closedBall,dist_zero_right,← D.change_norm E] at le

end Pointed
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
