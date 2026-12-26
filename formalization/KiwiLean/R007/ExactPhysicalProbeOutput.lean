import KiwiLean.R007.ExactPinnedRecordCoordinates
import KiwiLean.R007.ExactActualPinnedVector
import KiwiLean.R007.ExactPhysicalLateProbes
/-! Read any count, full area, or literal continuous min-cut from
the same two original Gibbs wings that are being conditioned on
their exact integer area. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped ENNReal Topology RealInnerProductSpace
def trueWingRead {w:ℕ}(M:ℝ)(q:Tilt)(L:ℕ)(v:Fin w→ℕ)(f:C(ℝ,ℝ)):ℝ:=
  ∑i,genuineWing q L v i*(f (knot M L (i.val+1))/sqrt M)
def probeCM (p:LateProbe):C(ℝ,ℝ):=⟨p.load,p.cont⟩
theorem wing_read_zero {w:ℕ}(M:ℝ)(q:Tilt)(L:ℕ)(z:Fin w→ℕ):trueWingRead M q L z 0=0:=by
  simp [trueWingRead]
theorem wing_read_neg {w:ℕ}(M:ℝ)(q:Tilt)(L:ℕ)(z:Fin w→ℕ)(f:C(ℝ,ℝ)):
    trueWingRead M q L z (-f)= -trueWingRead M q L z f:=by
  simp only [trueWingRead,ContinuousMap.neg_apply,neg_div,mul_neg,sum_neg_distrib]
theorem read_continuous_coordinate {w j:ℕ}(M:ℝ)(mp:0<M)(L:ℕ)(z:Fin w→ℕ)(f:Fin j→C(ℝ,ℝ))(i:Fin j):
    vectorRecord (rawRates M mp L) (loadRow M L (cmVec f)) z i=trueWingRead M (boltzTilt M mp) L z (f i):=by
  let proj:RecordSpace j→L[ℝ]ℝ:=PiLp.proj 2 _ i
  change proj (∑k:Fin w,centeredGeo _ _ • _) = _
  rw [map_sum];apply sum_congr rfl;intro k _
  change centeredGeo _ _ * ((1/sqrt M)*f i (knot M L (k.val+1)))=
    centeredGeo _ _ * (f i (knot M L (k.val+1))/sqrt M)
  simp only [rawRates]
  ring
theorem genuine_wing_probe {w:ℕ}(M:ℝ)(mp:0<M)(L:ℕ)(z:Fin w→ℕ)(s:LateProbe):
    trueWingRead M (boltzTilt M mp) L z (probeCM s)=s.read M L (genuineWing (boltzTilt M mp) L z):=by
  let p:=@rawRates w M mp L
  let i:Fin 1:=0
  have E:=congrArg (fun v:RecordSpace 1=>v i) (originalProbeRecord_eq mp L p (fun _:Fin 1=>s) z)
  have V:=read_continuous_coordinate M mp L z (fun _:Fin 1=>probeCM s) i
  change s.read M L (genuineWing (boltzTilt M mp) L z)=
    (vectorRecord (rawRates M mp L) (loadRow M L (cmVec (fun _:Fin 1=>probeCM s))) z) i at E
  exact V.symm.trans E.symm
namespace AreaMarkSequence
variable {M:ℕ→ℝ}{P:∀k,0<M k}
theorem source_shape_coordinate (x:AreaMarkSequence M P){j:ℕ}(F G:Fin j→C(ℝ,ℝ))(n:ℕ)(w:x.Space n)(i:Fin j):
    x.physicalRecord (cmVec F) (cmVec G) n w i=trueWingRead (M n) (boltzTilt (M n) (P n)) (x.L n) w.1 (F i)+
      trueWingRead (M n) (boltzTilt (M n) (P n)) (x.L n) w.2 (G i):=by
  change (vectorRecord _ _ w.1) i+(vectorRecord _ _ w.2) i=_
  rw [read_continuous_coordinate,read_continuous_coordinate]
end AreaMarkSequence
#print axioms genuine_wing_probe
#print axioms AreaMarkSequence.source_shape_coordinate
end KiwiLean.R007.BlockFourier.MacroBridge

