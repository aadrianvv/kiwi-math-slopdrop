import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Project a history weight onto the initial state.  The law of the
state need not be nondegenerate.  No regular conditional law is needed. -/
namespace KiwiLean.P4a
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section

variable {Ω S : Type*} [mΩ : MeasurableSpace Ω] [mS : MeasurableSpace S]
    {P : Measure Ω} [IsFiniteMeasure P] {μ : Measure S}
    {X : Ω → S} {W : Ω → ℝ} {D : Set S}

theorem projected_density (hX : Measurable X) (hl : P.map X = μ)
    (h₂ : MemLp W 2 P) (h₀ : ∀ᵐ ω ∂P, 0 ≤ W ω) :
    ∃ k : S → ℝ, Measurable k ∧ MemLp k 2 μ ∧ (∀ᵐ x ∂μ, 0 ≤ k x) ∧
      (P.withDensity (fun ω ↦ ENNReal.ofReal (W ω))).map X =
        μ.withDensity (fun x ↦ ENNReal.ofReal (k x)) := by
  subst μ
  have hm : mS.comap X ≤ mΩ := MeasurableSpace.comap_le_iff_le_map.mpr hX
  have hs : StronglyMeasurable[mS.comap X] (P[W | mS.comap X]) := stronglyMeasurable_condExp
  obtain ⟨k,hk,he⟩ := hs.exists_eq_measurable_comp
  have hn : ∀ᵐ ω ∂P, 0 ≤ P[W | mS.comap X] ω := condExp_nonneg h₀
  have hp : MemLp (P[W | mS.comap X]) 2 P := h₂.condExp (by norm_num)
  refine ⟨k,hk.measurable,?_,?_,?_⟩
  · rw [memLp_map_measure_iff hk.aestronglyMeasurable hX.aemeasurable,← he]
    exact hp
  · rw [ae_map_iff hX.aemeasurable (measurableSet_le measurable_const hk.measurable)]
    rw [he] at hn
    exact hn
  · apply Measure.ext
    intro A hA
    rw [Measure.map_apply hX hA,withDensity_apply _ (hX hA),withDensity_apply _ hA,
      setLIntegral_map hA hk.measurable.ennreal_ofReal hX]
    have hwa := h₂.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
    have hc : MeasurableSet[mS.comap X] (X ⁻¹' A) := ⟨A,hA,rfl⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hwa.integrableOn (ae_restrict_of_ae h₀),
      ← setIntegral_condExp hm hwa hc,
      ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn (ae_restrict_of_ae hn)]
    rw [he]
    rfl

theorem initial_density (hX : Measurable X) (hl : P.map X = μ) (hD : MeasurableSet D)
    (hw : Measurable W) (h₂ : MemLp W 2 P) (h₀ : ∀ᵐ ω ∂P, 0 ≤ W ω)
    (hp : 0 < ∫ ω, W ω ∂P) (hd : ∀ᵐ ω ∂P, W ω ≠ 0 → X ω ∈ D) :
    ∃ h : Lp ℝ 2 (μ.restrict D), h ≠ 0 ∧ (∀ᵐ x ∂μ.restrict D, 0 ≤ h x) ∧
      ∀ f : S → ℝ≥0∞, Measurable f →
        (∫⁻ ω, ENNReal.ofReal (W ω) * D.indicator f (X ω) ∂P) =
          ∫⁻ x, ENNReal.ofReal (h x) * f x ∂μ.restrict D := by
  obtain ⟨k,hk,hlp,hn,he⟩ := projected_density hX hl h₂ h₀
  let h := (hlp.restrict D).toLp k
  have ha : ⇑h =ᵐ[μ.restrict D] k := (hlp.restrict D).coeFn_toLp
  have htest (f : S → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ ω, ENNReal.ofReal (W ω) * D.indicator f (X ω) ∂P) =
        ∫⁻ x, ENNReal.ofReal (h x) * f x ∂μ.restrict D := by
    change (∫⁻ ω, ((fun z ↦ ENNReal.ofReal (W z)) * (D.indicator f ∘ X)) ω ∂P) = _
    rw [← lintegral_withDensity_eq_lintegral_mul _ hw.ennreal_ofReal
      ((hf.indicator hD).comp hX)]
    change (∫⁻ ω, D.indicator f (X ω) ∂(P.withDensity (fun ω ↦ ENNReal.ofReal (W ω)))) = _
    rw [← lintegral_map (hf.indicator hD) hX,he,
      lintegral_withDensity_eq_lintegral_mul _ hk.ennreal_ofReal (hf.indicator hD)]
    rw [← lintegral_indicator hD]
    apply lintegral_congr_ae
    filter_upwards [(ae_restrict_iff' hD).mp ha] with x hx
    by_cases h' : x ∈ D
    · simp only [Pi.mul_apply,indicator_of_mem h',hx h']
    · simp only [Pi.mul_apply,indicator_of_notMem h',mul_zero]
  refine ⟨h,?_,?_,htest⟩
  · intro hz
    have hu := htest (fun _ ↦ 1) measurable_const
    have hb : (∫⁻ ω, ENNReal.ofReal (W ω) ∂P) = 0 := by
      refine Eq.trans ?_ (hu.trans ?_)
      · apply lintegral_congr_ae
        filter_upwards [hd] with ω hω
        by_cases h' : W ω = 0
        · simp [h']
        · rw [indicator_of_mem (hω h'),mul_one]
      · rw [hz]
        refine (lintegral_congr_ae (g := 0) ?_).trans lintegral_zero_fun
        filter_upwards [Lp.coeFn_zero (μ := μ.restrict D) (E := ℝ) (p := 2)] with x hx
        rw [hx]
        simp
    rw [← ofReal_integral_eq_lintegral_ofReal (h₂.integrable (by norm_num)) h₀] at hb
    exact (ENNReal.ofReal_pos.mpr hp).ne' hb
  · filter_upwards [ha,ae_restrict_of_ae hn] with x hx h'
    exact hx.symm ▸ h'

#print axioms projected_density
#print axioms initial_density
end
end KiwiLean.P4a
