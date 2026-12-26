import KiwiLean.R404.DriveArcQuarter

/-! The upper endpoint of the whole west run has smaller lift than
the lower endpoint in the chart cut at the top east midpoint. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric QuadLimit Boundary
namespace Rhombus
open Square

namespace ArcRead
open scoped ComplexConjugate

variable {n : ℕ} {E : Pointed (sites n)} {x : ℝ}
  (eq : E.toDiskMap = charts n)
  (base : dist ((charts n).project (E.edge 0)) (Square.image n false true) ≤ 1/100)
  (tiny : meshAt n ≤ 1/100) (mem : x ∈ Icc 0 (2*π))

include eq base mem

theorem axis {p : ℝ} (pos : p ∈ Icc (π/2) π)
    (near : dist ((charts n).project (E.edge x))
      (Square.image n false true * direction p) ≤ 1/20) : |x-p| ≤ 1/5 := by
  let r := Square.image n false true
  have cmp : dist (E.d * direction p) (r * direction p) ≤ 1/100 := by
    rw [← eq,E.edge_project,at_zero,mul_one] at base
    rw [dist_eq_norm,← sub_mul,norm_mul,Boundary.unit,mul_one,← dist_eq_norm]
    exact base
  have close : dist (direction x) (direction p) ≤ 1/10 := by
    rw [← E.relative_edge x,← E.relative_edge p, E.relative_dist,E.edge_project p]
    have h : dist (E.project (E.edge x)) (r * direction p) ≤ 1/20 := by rwa [eq]
    exact (dist_triangle_right _ _ (r * direction p)).trans (by linarith)
  obtain ⟨j,le⟩ := Boundary.lift x p
  have jz : (0:ℤ) = j := by
    apply Boundary.lift_match (a:=0) (b:=x) mem.1 (by simpa using mem.2)
    · push_cast
      linarith only [(abs_le.mp le).1,close,pos.1,pi_gt_three]
    push_cast
    linarith only [(abs_le.mp le).2,close,pos.2,pi_gt_three]
  rw [← jz,Int.cast_zero,zero_mul,sub_zero] at le
  linarith

include tiny

theorem axis_top (m : E.edge x ∈ triangle true n n) : x < 3*π/4 := by
  have c : dist ((charts n).project (E.edge x)) (Square.image n true true) ≤ meshAt n :=
    (charts n).power_mesh _ (vertex_mem n true true) _ m.1 _ (center_tile _)
  have a : |x-π/2| ≤ 1/5 := by
    apply axis eq base mem ⟨le_rfl,half_le_self pi_pos.le⟩
    rw [formula,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.exp_pi_div_two_mul_I]
    exact (dist_triangle _ (Square.image n true true) _).trans (by linarith only [c,quarter n,tiny])
  linarith only [(abs_le.mp a).2,pi_gt_three]

theorem axis_bottom (m : E.edge x ∈ triangle true n (-(n:ℤ))) : 3*π/4 < x := by
  have c : dist ((charts n).project (E.edge x)) (Square.image n true false) ≤ meshAt n :=
    (charts n).power_mesh _ (vertex_mem n true false) _
      (by simpa [vertex,Square.rise,innerX] using m.1) _ (center_tile _)
  have a : |x-π| ≤ 1/5 := by
    apply axis eq base mem ⟨half_le_self pi_pos.le,le_rfl⟩
    rw [formula,Complex.exp_pi_mul_I,mul_neg_one,← antipode]
    exact c.trans (tiny.trans (by norm_num))
  linarith only [(abs_le.mp a).1,pi_gt_three]

#print axioms axis_top
#print axioms axis_bottom

end ArcRead

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
