import KiwiLean.R007.RawLocalConditionalMomentsCore
import KiwiLean.R007.RawLocalConditionalDensity
/-! Genuine finite-reference local-moment domination under an arbitrary
nonnegative monitored barrier. The constant is independent of the window,
the observation grid, the barrier and all additional raw packet probes.
Since F is arbitrary, applying the bound to a p-th power gives the desired
conditional p-th moment in terms of an unconditional 2p-th moment. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace

theorem actual_raw_local_moments {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ K:ℝ≥0∞, K≠⊤ ∧ ∀{T a b:ℝ},1≤T → 0≤a → a≤b → b≤T → b≤a+1 →
    ∀{ι κ:Type} [Countable ι] (t k:ι→ℝ) (u:κ→Driving), (∀i,t i∈Icc 0 T) → (∀i,0≤k i) →
    (∀i,sheetSupported (Ioc a b) (u i)) →
    let L:=sheetRead J (packetArgs t u a b)
    let A:= {w|∀i,J (interior T (t i)) w≤k i}
    ∀F:((κ⊕(ι⊕Bool))→ℝ)→ℝ≥0∞,Measurable F →
      (∫⁻x,F x ∂(P.restrict A).map L) ≤ P A*K*((∫⁻x,F x^(2:ℝ) ∂P.map L)^(1/(2:ℝ))) :=
  raw_moments_of_density law (actual_raw_local_density (J:=J) law)
end KiwiLean.R007.Gaussian
