import KiwiLean.R033.PrefixFiniteInvariance
import Mathlib.Probability.ConditionalProbability

/-! A cumulative tail path can be kept as an extra coordinate when taking
weak limits. Erasing it preserves stationarity as soon as the acceptance
test agrees almost surely under a fresh independent proposal. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter
open scoped ENNReal MeasureTheory
variable {X Y U V : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace V]

theorem prefix_invariant_factor {P : Measure (X × Y)} [IsFiniteMeasure P]
    {Q : Measure (U × V)} [IsFiniteMeasure Q]
    {γ : Measure X} [IsProbabilityMeasure γ] {ν : Measure U} [IsProbabilityMeasure ν]
    {r : X → U} {s : Y → V} (state : MeasurePreserving (Prod.map r s) P Q)
    (fresh : MeasurePreserving r γ ν)
    {A : Set (X × Y)} {B : Set (U × V)} (ma : MeasurableSet A) (mb : MeasurableSet B)
    (agree : ∀ᵐ z ∂P.prod γ, (z.2,z.1.2) ∈ A ↔ (r z.2,s z.1.2) ∈ B)
    (inv : prefixUpdateKernel γ A ∘ₘ P = P) :
    prefixUpdateKernel ν B ∘ₘ Q = Q := by
  classical
  rw [prefixKernel_realization _ _ ma] at inv
  rw [prefixKernel_realization _ _ mb, ← (state.prod fresh).map_eq,
    Measure.map_map (prefixUpdate_meas mb) (state.prod fresh).measurable]
  have commute : prefixUpdate B ∘ Prod.map (Prod.map r s) r =ᵐ[P.prod γ]
      Prod.map r s ∘ prefixUpdate A := by
    filter_upwards [agree] with z h
    by_cases hz : (z.2,z.1.2) ∈ A
    · simp [Function.comp_apply,prefixUpdate,prefixCandidate,hz,h.mp hz]
    · simp [Function.comp_apply,prefixUpdate,prefixCandidate,hz,mt h.mpr hz]
  rw [Measure.map_congr commute, ← Measure.map_map state.measurable (prefixUpdate_meas ma),
    inv,state.map_eq]

theorem conditioned_prefix_invariant (γ : Measure X) (σ : Measure Y)
    [IsProbabilityMeasure γ] [IsFiniteMeasure σ] {A : Set (X × Y)} (ma : MeasurableSet A) :
    prefixUpdateKernel γ A ∘ₘ (ProbabilityTheory.cond (γ.prod σ) A) =
      ProbabilityTheory.cond (γ.prod σ) A := by
  rw [ProbabilityTheory.cond,Measure.comp_smul,finite_prefix_invariant γ σ A ma]

#print axioms prefix_invariant_factor
#print axioms conditioned_prefix_invariant
end KiwiLean.R033
