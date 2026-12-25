import KiwiLean.R007.ExactOrientedPhysicalRecords
import KiwiLean.R007.ExactPhysicalProbeOutput
/-! Read row minus row and reversed column minus column
from precisely the same original Gibbs arrays and their two exact
area fibers. In particular signs agree on every continuous min-cut
and on the low slope gate, not only in distribution. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped ENNReal Topology RealInnerProductSpace
def selectedRead {w v:ℕ}(M:ℝ)(q:Tilt)(L K:ℕ)(A:ArrayPair w)(B:ArrayPair v)
    (s:Bool)(p:LateProbe):ℝ:=
  if s then p.read M K (genuineWing q K B.2)-p.read M L (genuineWing q L A.2)
       else p.read M L (genuineWing q L A.1)-p.read M K (genuineWing q K B.1)
namespace AreaMarkSequence
variable {M:ℕ→ℝ}{P:∀k,0<M k}
theorem source_oriented_coordinate (X Y:AreaMarkSequence M P){j:ℕ}(p:Fin j→LateProbe)(s:Fin j→Bool)
    (n:ℕ)(w:X.Space n)(v:Y.Space n)(i:Fin j):
    let U:=fun l=>orientedPart false (s l) (probeCM (p l));let V:=fun l=>orientedPart true (s l) (probeCM (p l))
    X.physicalRecord (cmVec fun l=>(U l).1) (cmVec fun l=>(U l).2) n w i+
    Y.physicalRecord (cmVec fun l=>(V l).1) (cmVec fun l=>(V l).2) n v i=
      selectedRead (M n) (boltzTilt (M n) (P n)) (X.L n) (Y.L n) w v (s i) (p i):=by
  intro U V
  rw [source_shape_coordinate,source_shape_coordinate]
  cases E:s i <;> simp [U,V,orientedPart,E,selectedRead,wing_read_zero,wing_read_neg,genuine_wing_probe,sub_eq_add_neg,add_comm]
end AreaMarkSequence
inductive LateWall where
| count
| cut(t:ℝ)
def LateWall.probe:LateWall→LateProbe
  | .count=>.count
  | .cut t=>.cut t
def LateWall.admissible(a:ℝ):LateWall→Prop
  | .count=>True
  | .cut t=>a≤t
theorem LateWall.lower {a y:ℝ}(p:LateWall)(h:p.admissible a)(hy:a≤y):
    min (1:ℝ) a≤(probeCM p.probe) y:=by
  cases p with
  | count=>exact min_le_left _ _
  | cut t=>exact le_min ((min_le_right (1:ℝ) a).trans h) ((min_le_right (1:ℝ) a).trans hy)
#print axioms AreaMarkSequence.source_oriented_coordinate
end KiwiLean.R007.BlockFourier.MacroBridge

