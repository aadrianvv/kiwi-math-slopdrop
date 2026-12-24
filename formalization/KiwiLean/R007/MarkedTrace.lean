import KiwiLean.P4a.MovingJensen
import KiwiLean.P4a.MarkovFuture
/-! An arbitrary measurable mark on the whole past may be compressed into
its honest Radon–Nikodym state density against *every* countable functional
of the future. This also applies when the mark has zero mass. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter KiwiLean.P4a KiwiLean.P4a.Moving
open scoped ENNReal
variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {μ : Measure S} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    [Add S] [MeasurableAdd₂ S] {Z : ℝ → Ω → S}

def pastPrice (P : Measure Ω) (μ : Measure S) (Z : ℝ → Ω → S)
    (s : ℝ) (A : Set (Prior S)) (x : S) : ℝ≥0∞ :=
  ENNReal.ofReal (density P (Z s) μ (prior Z s ⁻¹' A) x)

theorem marked_past_price (hm : MarkovState Z P) (hs : StationaryState Z P)
    (hz : ∀ t, Measurable (Z t)) (hl : ∀ t, HasLaw (Z t) μ P) {s : ℝ}
    {A : Set (Prior S)} (ha : MeasurableSet A) {ι : Type} [Countable ι]
    {q : ι → ℝ} (hq : ∀ i, 0≤q i) {F : (ι → S) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ w in prior Z s ⁻¹' A, F (fun i => Z (s+q i) w) ∂P) =
      ∫⁻ w, pastPrice P μ Z s A (Z s w) * F (fun i => Z (s+q i) w) ∂P := by
  let B := prior Z s ⁻¹' A
  let U := A.indicator (fun _ => (1:ℝ≥0∞))
  let v := pastPrice P μ Z s A
  have Umeas : Measurable U := measurable_const.indicator ha
  have vmeas : Measurable v := density_meas.ennreal_ofReal
  have Bmeas : MeasurableSet B := (prior_meas hz s) ha
  have hv : traceLaw P (Z s) B = μ.withDensity v :=
    traceLaw_eq (hz s) (by rw [(hl s).map_eq])
  have ind (f : Ω → ℝ≥0∞) :
      (∫⁻ w in B,f w ∂P) = ∫⁻ w, U (prior Z s w)*f w ∂P := by
    rw [← lintegral_indicator Bmeas]
    apply lintegral_congr
    intro w
    by_cases hw : prior Z s w∈A
    · simp [B,U,hw]
    · simp [B,U,hw]
  obtain ⟨k,hk,h⟩ := hm.future hs hz q hq hF
  let O : Iic (0:ℝ) := ⟨0,by simp⟩
  have vpast : Measurable (fun z : Prior S => v (z O)) := vmeas.comp (measurable_pi_apply _)
  have last := h s _ vpast
  simp only [prior,O,add_zero] at last
  refine (ind _).trans ((h s U Umeas).trans ((ind _).symm.trans ?_))
  calc
    (∫⁻ w in B,k (Z s w) ∂P) = ∫⁻ z,k z ∂traceLaw P (Z s) B := (lintegral_map hk (hz s)).symm
    _ = ∫⁻ z,v z*k z ∂μ := by rw [hv]; exact lintegral_withDensity_eq_lintegral_mul μ vmeas hk
    _ = ∫⁻ w,v (Z s w)*k (Z s w) ∂P := by
      conv_lhs => rw [← (hl s).map_eq]
      exact lintegral_map (vmeas.mul hk) (hz s)
    _ = _ := last.symm

#print axioms marked_past_price
end KiwiLean.R007.Gaussian
