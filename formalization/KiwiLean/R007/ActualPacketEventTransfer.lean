import KiwiLean.R007.LocalRandomizedMoment
import KiwiLean.R007.RawPacketEventLift
/-! Honest conditional probability for a bad event in one randomized,
measurably decoded geometric packet, on the full ambient sheet and seed;
uniform in the horizon, soft wall, packet location, and its dimension. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal
theorem actual_packet_event_transfer {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ C:ℝ,0≤C ∧ ∀{T a b:ℝ},1≤T → 0≤a → a≤b → b≤T → b≤a+1 →
    ∀{ι κ:Type} [Countable ι] (t k:ι→ℝ) (u:κ→Driving), (∀i,t i∈Icc 0 T) → (∀i,0≤k i) →
    (∀i,sheetSupported (Ioc a b) (u i)) →
    let L:=sheetRead J (packetArgs t u a b)
    let A:= {w|∀i,J (interior T (t i)) w≤k i}
    ∀{Y:Type} [MeasurableSpace Y] (ρ:Measure Y) [IsProbabilityMeasure ρ],
    ∀E:Set ((((κ⊕(ι⊕Bool))→ℝ)×Y)),MeasurableSet E →
     (P.prod ρ).real (((Prod.map L id) ⁻¹' E)∩(A ×ˢ univ))
       ≤ P.real A*C*Real.sqrt ((P.prod ρ).real ((Prod.map L id) ⁻¹' E)):=by
  obtain ⟨K,kf,bound⟩:=actual_local_randomized_moments (J:=J) law
  refine ⟨K.toReal,ENNReal.toReal_nonneg,?_⟩
  intro T a b ht ha hab hb width ι κ _ t k u ts ks us L A Y _ ρ _ E e
  have P₁:=statistic_event_of_moments (measure_ne_top P A) kf
    (bound ht ha hab hb width t k u ts ks us ρ) E e
  have mL:Measurable L:=Measurable.of_eval (fun _=>eval_meas J _)
  have m:=statistic_event_law P ρ L mL A E e
  change (((P.restrict A).map L).prod ρ).real E ≤ P.real A*K.toReal*Real.sqrt (((P.map L).prod ρ).real E) at P₁
  simp only [Measure.real] at P₁ ⊢
  rw [m.1,m.2] at P₁
  exact P₁
end KiwiLean.R007.Gaussian
