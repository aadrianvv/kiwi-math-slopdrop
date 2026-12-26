import KiwiLean.R007.EndCapRawDensityCore
import KiwiLean.R007.ActualEndCapSection
/-! Genuine joint domination for the *two* whole raw endpoint packets
under the full surviving law, including arbitrary horizon-dependent joint
sets of the two ends. There is no assumption of independence under survival. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal

theorem actual_endcap_raw_density {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (n:ℕ):∃ B α:ℝ,0<B ∧ 0≤α ∧ ∀ {T:ℝ},1≤T→∀{ι κ:Type} [Countable ι]
    (t k:ι→ℝ) (u:κ→Driving), (∀i,t i∈Icc 0 T)→(∀i,0≤k i)→(∀i,sheetSupported (capSupport T n) (u i))→
    let L:=sheetRead J (capArgs T n u)
    let A:={w|∀i,J (interior T (t i)) w≤k i}
    ∀S:Set ((κ⊕Bool)→ℝ),MeasurableSet S→ P ((L ⁻¹' S)∩A) ≤
      (∫⁻x in S, ENNReal.ofReal (B*(1+2*exp (n/2:ℝ)*(2+|x (.inr false)|+|x (.inr true)|))^α) ∂P.map L)*P A :=
  endcap_density_of_section law n (actual_endcap_section (J:=J) law n)
end KiwiLean.R007.Gaussian
