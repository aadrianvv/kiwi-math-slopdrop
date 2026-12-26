import KiwiLean.R007.ExactOrientedLoadLipschitz
import KiwiLean.R007.ExactScoreMeshProbe
/-! One finite Hilbert-norm cap works for BOTH oriented row/column
cuts on a bounded macroscopic interval and for both early slope tests.
Its size does not grow with the number of grid points. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology RealInnerProductSpace
def allLoadBound {a b:ℝ}(p:0<a)(h:a≤b)(B:ℝ):ℝ:=
  ‖signedWing false (flatWing p h)‖+‖signedWing true (flatWing p h)‖+
  ‖signedWing false (trueCutWing p h 0)‖+‖signedWing true (trueCutWing p h 0)‖+
  2*‖flatWing p h‖*B

theorem all_late_loads_bounded {a b B:ℝ}(p:0<a)(h:a≤b)(bp:0≤B)
    {I:Type*}(t:I→ℝ)(ht:∀i,|t i|≤B)(s:Bool)(i:Option I):
    ‖criterion p h s (meshWall t i).probe.load (meshWall t i).probe.cont‖≤allLoadBound p h B:=by
  have E:0≤2*‖flatWing p h‖*B:=by positivity
  have A:=norm_nonneg (signedWing false (flatWing p h))
  have C:=norm_nonneg (signedWing true (flatWing p h))
  have D:=norm_nonneg (signedWing false (trueCutWing p h 0))
  have F:=norm_nonneg (signedWing true (trueCutWing p h 0))
  cases i with
  | none=>
    change ‖signedWing s (flatWing p h)‖≤_
    cases s <;> unfold allLoadBound <;> linarith
  | some i=>
    change ‖signedWing s (trueCutWing p h (t i))‖≤_
    have l:=oriented_affine_lipschitz p h s (t i) 0
    rw[sub_zero] at l
    have H:=l.trans (mul_le_mul_of_nonneg_left (ht i) (by positivity))
    have K':‖signedWing s (trueCutWing p h (t i))‖≤
        ‖signedWing s (trueCutWing p h (t i))-signedWing s (trueCutWing p h 0)‖+
        ‖signedWing s (trueCutWing p h 0)‖:=by
      calc _ = ‖(signedWing s (trueCutWing p h (t i))-signedWing s (trueCutWing p h 0))+signedWing s (trueCutWing p h 0)‖:=by rw[sub_add_cancel]
           _ ≤ _:=norm_add_le .. 
    cases s <;> unfold allLoadBound <;> linarith only[K',H,A,C,D,F]
#print axioms all_late_loads_bounded
end KiwiLean.R007.BlockFourier.MacroBridge
