import KiwiLean.R404.Dec23SignedAreaEnvelopeSum
import KiwiLean.R404.Dec23SignedAreaPowers
import KiwiLean.R404.Dec23MicroscopicAreaPrice
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal Topology

theorem signed_area_vanishing_envelope {Λ K M D:ℝ}(Λ0:0≤Λ)(K1:1≤K)(env:CriticalEnvelope M D)(four:UniformFourBoxWindow Λ K):
    SignedAreaEnvelope Λ:=by
  obtain ⟨v,C,vp,C0,Δ⟩:=compact_microscopic_area_filter Λ0 K1 env four
  obtain ⟨w,wp,_,P⟩:=compact_endpoint_arm_power Λ0 K1 env four
  exact signed_envelope_of_local_prices vp wp C0 Δ P

#print axioms signed_area_vanishing_envelope
end KiwiLean.R404.Triangular.RecordCross
end
