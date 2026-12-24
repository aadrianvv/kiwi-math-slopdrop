import KiwiLean.R007.EndCapRawMomentsCore
import KiwiLean.R007.EndCapRawDensity
/-! Both compact raw ends together have a uniformly L²-dominated marginal
under survival, even if the barrier and the test depend on horizon.
This yields uniform absolute continuity of the joint cap law; no mixing
or exact discrete lattice assertion is embedded in this theorem. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
theorem actual_endcap_raw_moments {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (n:ℕ):∃ K:ℝ≥0∞,K≠⊤ ∧ ∀ {T:ℝ},1≤T→∀{ι κ:Type} [Countable ι]
    (t k:ι→ℝ) (u:κ→Driving), (∀i,t i∈Icc 0 T)→(∀i,0≤k i)→(∀i,sheetSupported (capSupport T n) (u i))→
    let L:=sheetRead J (capArgs T n u)
    let A:={w|∀i,J (interior T (t i)) w≤k i}
    ∀F:((κ⊕Bool)→ℝ)→ℝ≥0∞,Measurable F →
      (∫⁻x,F x ∂(P.restrict A).map L) ≤ P A*K*((∫⁻x,F x^(2:ℝ) ∂P.map L)^(1/(2:ℝ))) :=
  endcap_moments_of_density law n (actual_endcap_raw_density (J:=J) law n)
end KiwiLean.R007.Gaussian
