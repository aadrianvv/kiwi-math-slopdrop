import KiwiLean.R404.Dec23FixedCellArmGate
import KiwiLean.R404.TriangularEuclideanArmConditioning

/-! Literal Cartesian square used for the ordinary fixed-annulus critical
cluster measure. The observation cell is half-open to give a disjoint grid;
the larger cell has the actual unit-step inner vertex boundary. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal symmDiff Classical

def cartesianCell (o:PhysicalPlane)(B:ℝ):Set Site:={z|∀i:Fin 2,|(equilateral z) i-o i|≤B}
def cartesianHalfOpen (o:PhysicalPlane)(B:ℝ):Set Site:=
  {z|∀i:Fin 2,o i-B≤(equilateral z) i ∧ (equilateral z) i<o i+B}

private theorem half_in_closed {o:PhysicalPlane}{B:ℝ}{z:Site}(h:z∈cartesianHalfOpen o B):z∈cartesianCell o B:=by
  intro i
  exact abs_le.mpr ⟨by linarith only [(h i).1],by linarith only [(h i).2]⟩

private theorem coord_abs_le_dist (x y:PhysicalPlane)(i:Fin 2):|x i-y i|≤dist x y:=by
  simpa only [Real.dist_eq] using PiLp.dist_apply_le x y i

private theorem plane_dist_sq (x y:PhysicalPlane):
    dist x y^2=(x 0-y 0)^2+(x 1-y 1)^2:=by
  rw [dist_eq_norm,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  simp only [PiLp.sub_apply,Real.norm_eq_abs,sq_abs]

private theorem coordinate_edge_le {u v:Site}(adj:adjacent u v)(i:Fin 2):|(equilateral u) i-(equilateral v) i|≤1:=by
  have E:dist (equilateral u) (equilateral v)=1:=by
    rw [dist_comm,dist_eq_norm,←equilateral_sub_eq]
    exact euclideanRadius_sub_of_adjacent adj
  exact (coord_abs_le_dist _ _ i).trans_eq E

/-- A fixed square suffices in both couplings. It is not a site-centered
disk that changes as one moves between points of the critical measure. -/
theorem critical_cartesian_one_arm_gate {o:PhysicalPlane}{B:ℝ} (big:32≤B){z:Site}
    (loc:z∈cartesianHalfOpen o (B/32))(v:ArmLabels):
    (v∈siteArmFlag critical (7*B/4) z→firstRimGate (cartesianCell o B) v z) ∧
    (firstRimGate (cartesianCell o B) v z→v∈siteArmFlag critical ((7*B/4)/2) z):=by
  have zc:=half_in_closed loc
  have bp:0<B:=by linarith only [big]
  apply firstRimGate_between_flags (by positivity)
  · intro i
    exact (zc i).trans (by linarith only [big])
  · intro u cu
    have d (i:Fin 2):|(equilateral z) i-(equilateral u) i|≤33*B/32:=by
      calc _ ≤ |(equilateral z) i-o i|+|o i-(equilateral u) i|:=abs_sub_le _ _ _
           _ ≤ B/32+B:=add_le_add (zc i) (by simpa only [abs_sub_comm (o i)] using cu i)
           _ = _:=by ring
    have h (i:Fin 2):((equilateral z) i-(equilateral u) i)^2≤(33*B/32)^2:=by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (d i) 2
    have E:=plane_dist_sq (equilateral z) (equilateral u)
    nlinarith only [E,h 0,h 1,mul_self_pos.mpr bp.ne',sq_nonneg (dist (equilateral z) (equilateral u)),dist_nonneg (x:=equilateral z) (y:=equilateral u)]
  · intro u _ w uw out
    have notin:¬∀i:Fin 2,|(equilateral w) i-o i|≤B:=out
    obtain ⟨i,far⟩:=not_forall.mp notin
    have a:=abs_sub_le ((equilateral w) i) ((equilateral u) i) (o i)
    have c:=abs_sub_le ((equilateral u) i) ((equilateral z) i) (o i)
    have step:=coordinate_edge_le uw i
    have dist:=coord_abs_le_dist (equilateral z) (equilateral u) i
    rw [abs_sub_comm ((equilateral w) i) ((equilateral u) i)] at a
    rw [abs_sub_comm ((equilateral u) i) ((equilateral z) i)] at c
    linarith only [lt_of_not_ge far,a,c,step,dist,zc i,big]

#print axioms critical_cartesian_one_arm_gate
end KiwiLean.R404.Triangular.RecordCross
end
