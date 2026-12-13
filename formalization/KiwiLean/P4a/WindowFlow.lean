import KiwiLean.P4a.RestrictedPair
import KiwiLean.P4a.WindowGrid

/-! The two-endpoint densities define a semigroup of contractions at
all positive real times, for every continuous version of the output. -/
namespace KiwiLean.P4a
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {μ : Measure S} {K : ℝ → S × S → ℝ} {D : Set S}
    {Z : ℝ → Ω → S} {Y : ℝ → Ω → ℝ} {g : S → ℝ}
    {T : ℝ → Lp ℝ 2 (μ.restrict D) →L[ℝ] Lp ℝ 2 (μ.restrict D)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [Add S] [MeasurableAdd₂ S]

theorem MarkovState.flow (hm : MarkovState Z P) (hs : StationaryState Z P)
    (hZ : ∀ t, Measurable (Z t)) (hl : ∀ s, HasLaw (Z s) μ P) (hg : Measurable g)
    (he : ∀ s, Y s =ᵐ[P] g ∘ Z s) (hc : ∀ ω, Continuous (fun t ↦ Y t ω))
    (hD : MeasurableSet D)
    (hk : ∀ t > 0, KernelAction (μ.restrict D) (K t) (T t))
    (hp : ∀ t > 0, (P.restrict (window Z g (grid t) 0)).map (fun ω ↦ (Z 0 ω,Z t ω)) =
      ((μ.restrict D).prod (μ.restrict D)).withDensity (fun p ↦ ENNReal.ofReal (K t p))) :
    (∀ t > 0, ‖T t‖ ≤ 1) ∧ (∀ s t : ℝ, 0 < s → 0 < t → T (s+t) = (T s).comp (T t)) := by
  refine ⟨fun t ht ↦ (hk t ht).restricted_contraction hD (hZ _) (hZ _)
    (hl _) (hl _) (hp _ ht),fun s t h₁ h₂ ↦ ?_⟩
  have h₃ := add_pos h₁ h₂
  have h := hp (s+t) h₃
  rw [Measure.restrict_congr_set (window_add he hc h₁.le h₂.le)] at h
  exact (hk s h₁).compose (hk t h₂) (hk _ h₃) fun _ hf ↦ hm.compose hs hZ hl hg
    (grid s) (grid t) h₁.le h₂.le (fun i ↦ (grid_mem h₁.le i).2)
    (fun i ↦ (grid_mem h₂.le i).1) hD (hk s h₁).meas (hk t h₂).meas
    (hk _ h₃).meas (hp _ h₁) (hp _ h₂) h hf

#print axioms MarkovState.flow
end
end KiwiLean.P4a
