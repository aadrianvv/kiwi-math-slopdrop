import KiwiLean.R007.ActualPacketSectionCore
import KiwiLean.R007.OutsidePacketPrice
/-! Genuine finite-interval local-noise section estimate. The two
exports, not the supremum of Brownian noise on the packet, suffice.
All constants are shared by all windows, unit sub-packets, arbitrary
nonnegative barriers, and arbitrary extra local Gaussian observables. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal

theorem actual_packet_section {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ B α:ℝ,0<B ∧ 0≤α ∧ ∀{T a b:ℝ},1≤T → 0≤a → a≤b → b≤T → b≤a+1 →
    ∀{ι κ:Type} [Countable ι] (t k:ι→ℝ) (u:κ→Driving), (∀i,t i∈Icc 0 T) → (∀i,0≤k i) →
    (∀i,sheetSupported (Ioc a b) (u i)) →
    let _L:=sheetRead J (packetArgs t u a b);let R:=sheetRead J (fun i=>outsidePacket T a b (t i))
    ∀x:((κ⊕(ι⊕Bool))→ℝ),(P.map R).real (Prod.mk x ⁻¹' packetTest t a b k)≤
      B*(1+exp (1/2)*packetRadius x)^α*P.real {w|∀i,J (interior T (t i)) w≤k i} :=
  packet_section_of_price law (outside_packet_price law)
end KiwiLean.R007.Gaussian
