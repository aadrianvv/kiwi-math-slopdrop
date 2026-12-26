import KiwiLean.R398.ArmDomain
import KiwiLean.R404.Dec26TranslatedRectangleVote
import KiwiLean.R404.Dec26OrdinaryMarginalSpectrum

/-! Price the error of the original microscopic read by two **marginal**
canonical prices at rational dilations. Even when the original aperture
is exceptional, the positive slack of both inclusions allows a nearby
regular aperture for the same-field reference read. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory RimRead KiwiLean.R404.GPSRoom
open KiwiLean.R398.Arm (critical)
open scoped ENNReal Topology Classical
attribute [local instance] ensembleBorelMeas ensembleBorel

private def originalWidth (Q:Query){s w:ℝ}(sp:0<s)(one:s≤1)(wp:0<w):
    MeshRead Q (s•mid Q.domain) s w where
  sites:=(MeshRead.original Q sp.le one (div_pos wp sp)).sites
  ports:=(MeshRead.original Q sp.le one (div_pos wp sp)).ports
  room_buffer:=(MeshRead.original Q sp.le one (div_pos wp sp)).room_buffer
  ports_buffer:=by
    intro k
    have H: s*(w/s)=w:=by field_simp [sp.ne']
    simpa only [H] using (MeshRead.original Q sp.le one (div_pos wp sp)).ports_buffer k

variable {Ω:Type*}[MeasurableSpace Ω]{μ:Measure Ω}[IsProbabilityMeasure μ]{F:ℕ→Ω→Config}{Q:Query}

theorem rational_raw_bracket (P:RoomProvider μ F Q)(mp:∀n,MeasurePreserving (F n) μ (siteLaw critical))
    {M t s:ℝ}(slope:Sloping Q M)(hs:Admissible M t s)(one:s≤1)
    {a b:ℚ}(ha:Admissible M t a)(hb:Admissible M t b)(as':(a:ℝ)<s)(sb:s<(b:ℝ)):
    ∃ (L U B:ℕ→Set Ω),eventCauchy μ B ∧
      (∀n, μ.real (L n)=μ.real (F n ⁻¹' (localCanonical P M t ha).vote n)) ∧
      (∀n, μ.real (U n)=μ.real (F n ⁻¹' (localCanonical P M t hb).vote n)) ∧
      ∀ᶠ n in atTop,MeasurableSet (L n) ∧
        L n⊆F n ⁻¹' Q.openAt ((M*s+t)/s) ((M*s+t)/s) (subMesh s n) ∧ L n⊆B n ∧
        F n ⁻¹' Q.openAt ((M*s+t)/s) ((M*s+t)/s) (subMesh s n)⊆U n ∧ B n⊆U n:=by
  let c:=s•mid Q.domain
  let D:=P c s hs.1
  let score(x:Ω):=rectScore (centeredLow Q c s) (centeredHigh Q c s) (D.list.K x)
  have m:Measurable score:=(continuous_rectScore ..).measurable.comp D.list.measurableLimit
  have lower:=sloping_nested Q c (t:=t) slope as'
  have upper:=sloping_nested Q c (t:=t) slope sb
  obtain ⟨w,range,regular,bridge⟩:=good_reference_width μ score m Q c s hs.2.1 hs.2.2
    (Lcorner Q c a (M*(a:ℝ)+t)) (Hcorner Q c a (M*(a:ℝ)+t))
    (Lcorner Q c b (M*(b:ℝ)+t)) (Hcorner Q c b (M*(b:ℝ)+t)) lower upper
  let L:=(localCanonical P M t ha).shift c
  let U:=(localCanonical P M t hb).shift c
  let A:=originalWidth Q (by linarith only [hs.1]) one hs.2.1
  let B:=MeshRead.canonical Q c s w range.1 D
  have cauchy:eventCauchy μ (fun n=>F n ⁻¹' B.vote n):=
    (canonical_local_price μ F (fun n=>(mp n).measurable) Q c _ _ D hs.1 range.1 range.2 regular).1
  refine ⟨fun n=>F n ⁻¹' L.vote n,fun n=>F n ⁻¹' U.vote n,fun n=>F n ⁻¹' B.vote n,
    cauchy,fun n=>MeshRead.shift_price μ F mp _ c n,fun n=>MeshRead.shift_price μ F mp _ c n,?_⟩
  have LA:=MeshRead.below L A as' lower
  have LB:=MeshRead.below L B as' (fun k=>(bridge k).1)
  have AU:=MeshRead.below A U sb upper
  have BU:=MeshRead.below B U sb (fun k=>(bridge k).2)
  filter_upwards [LA,LB,AU,BU] with n la lb au bu
  exact ⟨(L.measured n).preimage (mp n).measurable,preimage_mono la,preimage_mono lb,
    preimage_mono au,preimage_mono bu⟩

#print axioms rational_raw_bracket
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
