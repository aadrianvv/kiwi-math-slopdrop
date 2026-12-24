import KiwiLean.R007.FiniteBlockPrice
import KiwiLean.R007.ContinuousUnitContactCore
/-! Genuine continuum near-contact on a *moving* unit interval, conditional on
survival of the whole finite Gaussian window against an arbitrary continuous
nonnegative wall. The small-band estimate is relative, even for rare survival. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal
theorem finite_continuous_unit_contact {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ c:ℝ,0≤c ∧ ∀ {s T:ℝ},0≤s→s+1≤T→∀ (U:ℝ→Ω→ℝ) (b:ℝ→ℝ),
    (∀t,Measurable (U t))→(∀w,Continuous (fun t=>U t w))→
    (∀t∈Icc 0 T,⇑(J (interior T t))=ᵐ[P] U t)→Continuous b→(∀t∈Icc s (s+1),0≤b t)→
    ∀ ε:ℝ,0<ε→ε≤1/2→
    let A:={w|∀t∈Icc 0 T,U t w≤b t}
    P.real (A ∩ {w|∃x∈Icc 0 1,b (s+x)-ε≤U (s+x) w})≤c*ε*P.real A :=
  continuous_unit_contact_of_price (X:=fun T t=>J (interior T t)) (finite_interval_block_cost law)
end KiwiLean.R007.Gaussian
