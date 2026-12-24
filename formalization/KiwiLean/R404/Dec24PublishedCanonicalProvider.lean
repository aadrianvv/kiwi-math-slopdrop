import KiwiLean.R404.Dec24CanonicalWindowFromOrdinary
import KiwiLean.R404.Dec24CanonicalUniformWindows
/-! Native positive record inputs from the published original percolation
results. Two colours, true conditioned interior tail, and all tilts in the
entire finite canonical window are produced rather than separately assumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory Clock RectPivotal
open scoped ENNReal Topology
theorem positive_records_from_nolin {ε q g η c d:ℝ} (P:PublishedStrips ε q g η)
    (amp:PublishedLengthAmplification)(oneWord:PublishedOneWord)(dp:0<d)
    (sharp4:PowerOrder (fun R=>Clock.weight (diskExit R)) c)
    (sharp1:Tendsto (fun r:ℝ=>r^armExponent*KiwiLean.R398.Arm.diskProb r) atTop (𝓝 d)) :
    PositiveRecordInputs := by
  obtain ⟨lmin,J,w,b,K,lo,j,_,bp,kp,q1,uniform⟩:=canonical_uniform_windows P amp oneWord dp sharp4 sharp1
  apply positiveRecordInputs_of_ordinary_windows P.positive_q q1 bp kp.le j lo
  intro l p hl band
  obtain ⟨pl,pu,m1,scale,op,dual,all⟩:=uniform l hl p band
  exact ⟨pl,pu,⟨⌊w*l⌋₊,m1,scale,op,dual⟩,all 0⟩
#print axioms positive_records_from_nolin
end KiwiLean.R404.Triangular.OrdinaryArms
