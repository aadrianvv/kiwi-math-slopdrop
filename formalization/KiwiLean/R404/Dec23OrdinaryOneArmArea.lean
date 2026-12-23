import KiwiLean.R404.Dec23SignedSoftOccupation
import KiwiLean.R404.Dec23CartesianOneArmMeasure
/-! The continuous soft proxy uses only the ordinary critical measure of sites linked to the boundary of one fixed square (GPS, cluster measures, 5.1; CCK, equation (21), Theorem 4.19), not the collection of critical or nearcritical cluster area measures. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory TopologicalSpace KiwiLean.R398.Arm Pivotal
open scoped ENNReal NNReal Classical

theorem signed_soft_occupation_from_fixed_square (W:Finset Site)(o:PhysicalPlane)(B:ℝ)(big:32≤B)
    (loc:∀z∈W,z∈cartesianHalfOpen o (B/32))
    (frame:Set Site)(p:Icc (0:ℝ) 1)(v:ArmLabels)(x:Site)
    {s t:ℕ}{R e:ℝ}(sp:0<s)(st:s≤t)(room:4*(t:ℝ)<7*B/4)
    (buf:∀z∈W,cellBuffer frame z (7*B/4))
    (large:pieceSpans (thresholdBoard frame p v) x (2*(7*B/4)))
    (C:Finset Site)(c:C.Nonempty)(exactC:(C:Set Site)=sitePiece (thresholdBoard frame p v) x)
    (rp:0<R)(ep:0<e)(buffer:2*e*R≤((s-1:ℕ):ℝ)):
    |((W.filter (fun z=>z∈C)).card:ℝ)-
      ((areaClusterMeasure R 1 (W.filter (firstRimGate (cartesianCell o B) v))).testAgainstNN
        (UnmarkedArea.nearCollar ep (areaFiniteSupport R C c)):ℝ)|≤
      flippedSiteCount W p critical (7*B/4) v+flippedSiteCount W p critical ((7*B/4)/2) v+crowdedSiteCount W p s t v:=
  signed_gate_soft_occupation W frame p v x sp st room buf large C c exactC _
    (fun z wz=>critical_cartesian_one_arm_gate big (loc z wz) v) rp ep buffer

#print axioms signed_soft_occupation_from_fixed_square
end KiwiLean.R404.Triangular.RecordCross
end
