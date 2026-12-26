import KiwiLean.R033.CumulativeJumps
import KiwiLean.R033.SignMeshPrice
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

def physicalCumulative (F:FBM (1/2)){n:ℕ}(z:SignBlock F n) (q:ℝ)(b closed:Bool)(y:ℝ):ℝ:=
  ∑j:Fin n⊕Fin n,jumpRead closed (signPosition n q j)
    (signLetter n (zeroExtend z.2.1.1) (zeroExtend z.2.2.1) (if b then -1 else 1) j) y

def fullPrimitiveMatch (F:FBM (1/2))(n:ℕ)(z:SignBlock F n):Prop:=
  ∀q:ℝ,∀b closed:Bool,∀y∈Icc q (q+2*(n:ℝ)),
  |physicalCumulative F z q b closed y-signedB F z.1.1 z.1.2 b (y-q)|≤sqrt (signBlockPrice F n z)

theorem mesh_primitive_match (F:FBM (1/2)){n:ℕ}(np:0<n)(z:SignBlock F n)
    (match0:exactEvenCells F z):fullPrimitiveMatch F n z:=by
  obtain ⟨i0,j0,plus,minus⟩:=match0
  intro q b closed y hy
  have B:=two_sign_cumulative F z.1.1 z.1.2 (zeroExtend z.2.1.1) (zeroExtend z.2.2.1)
     (zeroExtend z.2.1.2) (zeroExtend z.2.2.2) np i0 j0 plus minus q b closed y hy
  apply B.trans
  rw [zeroExtend_difference,zeroExtend_difference]
  exact Real.le_sqrt_of_sq_le (by
    have V:=four_price_amplitudes (runAbs (zeroExtend (fun j=>z.2.1.1 j-z.2.1.2 j)) n)
      (runAbs (zeroExtend (fun j=>z.2.2.1 j-z.2.2.2 j)) n) (cellRadius F (2*n) z.1.1) (cellRadius F (2*n) z.1.2)
    simpa only [cellRadius,Real.sq_sqrt (sqrt_nonneg _),signBlockPrice,brownPrice,pathLoss,finiteGap,cellEnvelopeSq] using V)

#print axioms mesh_primitive_match
end KiwiLean.R033
