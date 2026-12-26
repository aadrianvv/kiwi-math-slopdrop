import KiwiLean.R404.QuadArcPair
import KiwiLean.R404.QuadOrder
import KiwiLean.R404.QuadAngles
import KiwiLean.R404.QuadEndpoint

/-! Transfer the four physical chord lower bounds to
angular gaps in the selected order. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

open scoped ComplexConjugate
namespace Square
variable {n : ℕ} {D : Pointed (sites n)} {A B : Set Site} {z : Triple}

theorem separation (eq : D.toDiskMap = charts n)
    (tiny : meshAt n ≤ 1/100) (m : Arc.Marks (sites n) A B D z)
    (left : pairClose n true (D.edge 0) (D.edge (z 0)))
    (right : pairClose n false (D.edge (z 1)) (D.edge (z 2))) : Gap z (5/4) := by
  have cmp (i j : ℝ) (le : i ≤ j) {w u t v : Bool} (ne : (w,u) ≠ (t,v))
      (a : dist ((charts n).project (D.edge i)) (image n w u) < 1/100)
      (b : dist ((charts n).project (D.edge j)) (image n t v) < 1/100) : i + 5/4 ≤ j := by
    have low := corner_lower tiny ne
    have up : dist ((charts n).project (D.edge i)) ((charts n).project (D.edge j)) ≤ j-i := by
      rw [← eq,← D.relative_dist,D.relative_edge,D.relative_edge,dist_comm]
      exact (Boundary.upper _ _).trans_eq (abs_of_nonneg (sub_nonneg.mpr le))
    rw [dist_comm] at a
    linarith only [low,up,a,b,dist_triangle (image n w u) ((charts n).project (D.edge i))
      (image n t v),dist_triangle ((charts n).project (D.edge i))
      ((charts n).project (D.edge j)) (image n t v)]
  obtain ⟨i,p,q⟩ := left
  obtain ⟨j,r,s⟩ := right
  have last : D.edge (2*π) = D.edge 0 := by simpa using D.edge_periodic 0
  have final := cmp (z 2) (2*π) m.endpt.le (w:=false) (u:=!j) (t:=true) (v:=i)
    (by simp) s (by rwa [last])
  exact ⟨by simpa only [zero_add] using cmp _ _ m.start.le (by simp) p q,
    cmp _ _ m.next.le (by simp) q r,cmp _ _ m.last.le (by simp) r s,final⟩

theorem short {x y : ℝ} (low : 5/4 ≤ y-x) (high : y-x ≤ 2*π-15/4)
    (D : Pointed (sites n)) :
    conj (D.project (D.edge x)) * D.project (D.edge y) ∈ minor := by
  refine ⟨y-x,⟨low,high⟩,?_⟩
  have sum : D.project (D.edge y) = D.project (D.edge x)*direction (y-x) := by
    rw [D.edge_project,D.edge_project,mul_assoc,← dir_add,show x+(y-x)=y by ring]
  have unit : ‖D.project (D.edge x)‖ = 1 := by rw [D.edge_project,norm_mul,D.unit,Boundary.unit,one_mul]
  rw [sum,← mul_assoc,mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq,
    unit,one_pow,Complex.ofReal_one,one_mul]

#print axioms separation
end Square

end
end KiwiLean.R404.Triangular.QuadLimit
