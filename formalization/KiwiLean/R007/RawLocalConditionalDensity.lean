import KiwiLean.R007.RawLocalConditionalDensityCore
import KiwiLean.R007.ActualPacketSection
/-! Explicit absolute continuity bound for all local marks of the actual
finite Gaussian reference, under arbitrarily long survival. No bare
conditional-law statement or assumed comparison measure appears. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal

theorem actual_raw_local_density {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ B α:ℝ,0<B ∧ 0≤α ∧ ∀{T a b:ℝ},1≤T → 0≤a → a≤b → b≤T → b≤a+1 →
    ∀{ι κ:Type} [Countable ι] (t k:ι→ℝ) (u:κ→Driving), (∀i,t i∈Icc 0 T) → (∀i,0≤k i) →
    (∀i,sheetSupported (Ioc a b) (u i)) →
    let L:=sheetRead J (packetArgs t u a b)
    let A:= {w|∀i,J (interior T (t i)) w≤k i}
    ∀ S:Set ((κ⊕(ι⊕Bool))→ℝ),MeasurableSet S →
      P ((L ⁻¹' S) ∩ A) ≤ (∫⁻x in S,ENNReal.ofReal (B*(1+exp (1/2)*packetRadius x)^α) ∂P.map L)*P A :=
  raw_local_density_of_section law (actual_packet_section (J:=J) law)
end KiwiLean.R007.Gaussian
