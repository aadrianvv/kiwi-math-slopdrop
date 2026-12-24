import KiwiLean.R007.RawLocalConditionalMoments
import KiwiLean.R007.LocalMomentAuxiliary
/-! The genuine relative local-moment price persists after adjoining any independent
randomizer; this covers resampled integer increments and independent sum noise. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace

theorem actual_local_randomized_moments {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ K:ℝ≥0∞, K≠⊤ ∧ ∀{T a b:ℝ},1≤T → 0≤a → a≤b → b≤T → b≤a+1 →
    ∀{ι κ:Type} [Countable ι] (t k:ι→ℝ) (u:κ→Driving), (∀i,t i∈Icc 0 T) → (∀i,0≤k i) →
    (∀i,sheetSupported (Ioc a b) (u i)) →
    let L:=sheetRead J (packetArgs t u a b)
    let A:= {w|∀i,J (interior T (t i)) w≤k i}
    ∀{Y:Type} [MeasurableSpace Y] (ρ:Measure Y) [IsProbabilityMeasure ρ],
    ∀F:(((κ⊕(ι⊕Bool))→ℝ)×Y)→ℝ≥0∞,Measurable F →
      (∫⁻x,F x ∂((P.restrict A).map L).prod ρ) ≤ P A*K*((∫⁻x,F x^(2:ℝ) ∂(P.map L).prod ρ)^(1/(2:ℝ))) := by
  obtain ⟨K,kf,bound⟩:=actual_raw_local_moments law
  refine ⟨K,kf,?_⟩
  intro T a b ht ha hab hb width ι κ _ t k u ts ks us L A Y _ ρ _ F mF
  exact local_moment_auxiliary (ρ:=ρ) (K:=P A*K) (bound ht ha hab hb width t k u ts ks us) F mF
end KiwiLean.R007.Gaussian
