import KiwiLean.R033.FourPhysicalPolynomial
import KiwiLean.R033.CompactDecision
/-! For every degree n the first m sites in either orientation, up to the
true split, are exactly the untouched coupled coefficient prefix. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal
def orderedDegree (F:FBM (1/2))(n:ℕ)(v:Bool)(z:Fin 3→DyadicWorld F)(j:ℕ):ℝ:=
  degreeAssembly F n z (if v then n-j else j)
def orderedReplica (F:FBM (1/2))(v:Bool)(z:Fin 3→DyadicWorld F):DyadicWorld F:=if v then z 1 else z 0

theorem orderedDegree_prefix {F:FBM (1/2)}(z:Fin 3→DyadicWorld F){n m:ℕ}(mh:m≤2*(n/4))(v:Bool):
    (fun j:Fin m=>orderedDegree F n v z j.val)=(fun j:Fin m=>ordinaryPhysicalStream F (orderedReplica F v z) j.val):=by
  funext j
  have hj:j.val<2*(n/4):=j.isLt.trans_le mh
  cases v with
  | false=>simp only [orderedDegree,orderedReplica,degreeAssembly,threePiece,Bool.false_eq_true,ite_false,ite_eq_left hj]
  | true=>
    have s:¬n-j.val<2*(n/4):=by omega
    have e:n-(n-j.val)=j.val:=by omega
    simp only [orderedDegree,orderedReplica,degreeAssembly,threePiece,ite_true,ite_eq_right s,e,ite_eq_left hj]
#print axioms orderedDegree_prefix
end KiwiLean.R033
