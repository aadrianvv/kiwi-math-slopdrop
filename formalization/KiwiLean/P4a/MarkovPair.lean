import KiwiLean.P4a.PricePairing
import KiwiLean.P4a.InitialDensity

/-! A single pair of nonzero nonnegative L² vectors represents all
positive horizons. The first is a projected history weight; the terminal
vector is one for the restricted stationary measure. -/
namespace KiwiLean.P4a
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {Ω S ι : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure S} [IsProbabilityMeasure μ]
    [Add S] [MeasurableAdd₂ S] [Countable ι] {Z : ℝ → Ω → S} {g : S → ℝ}
    {D : Set S} {W : Ω → ℝ}

/-- The factor through the prior may be arbitrary outside the law of the history. -/
theorem MarkovState.weighted (hm : MarkovState Z P) (hs : StationaryState Z P)
    (hZ : ∀ t, Measurable (Z t)) (hl : ∀ s, HasLaw (Z s) μ P) (hg : Measurable g)
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) {t : ℝ} (ht : 0 ≤ t)
    (hD : MeasurableSet D) {K : S × S → ℝ} (hK : Measurable K)
    (hp : (P.restrict (window Z g q 0)).map (fun ω ↦ (Z 0 ω,Z t ω)) =
      ((μ.restrict D).prod (μ.restrict D)).withDensity (fun p ↦ ENNReal.ofReal (K p)))
    {w : Prior S → ℝ} (hw : Measurable w)
    (he : W =ᵐ[P] fun ω ↦ w (prior Z 0 ω)) :
    (∫⁻ ω in window Z g q 0, ENNReal.ofReal (W ω) ∂P) =
      ∫⁻ ω, ENNReal.ofReal (W ω) *
        D.indicator (price (μ.restrict D) K (fun _ ↦ 1)) (Z 0 ω) ∂P := by
  have ha := hm.priced hs hZ hl hg q hq ht hD hK hp
    (measurable_const (a := (1 : ℝ≥0∞))) 0 hw.ennreal_ofReal
  simp only [mul_one] at ha
  refine Eq.trans ?_ (ha.trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae he] with ω hω
    rw [hω]
  · apply lintegral_congr_ae
    filter_upwards [he] with ω hω
    rw [hω]

theorem MarkovState.pairing (hm : MarkovState Z P) (hs : StationaryState Z P)
    (hZ : ∀ t, Measurable (Z t)) (hl : ∀ s, HasLaw (Z s) μ P) (hg : Measurable g)
    (q : ℝ → ι → ℝ) (hq : ∀ t, 0 < t → ∀ i, 0 ≤ q t i)
    (hD : MeasurableSet D) (K : ℝ → S × S → ℝ)
    (hK : ∀ t, 0 < t → Measurable (K t))
    (h₂ : ∀ t, 0 < t → MemLp (K t) 2 ((μ.restrict D).prod (μ.restrict D)))
    (h₀ : ∀ t, 0 < t → ∀ᵐ z ∂(μ.restrict D).prod (μ.restrict D), 0 ≤ K t z)
    (hp : ∀ t, 0 < t → (P.restrict (window Z g (q t) 0)).map (fun ω ↦ (Z 0 ω,Z t ω)) =
      ((μ.restrict D).prod (μ.restrict D)).withDensity (fun p ↦ ENNReal.ofReal (K t p)))
    (hW : Measurable W) (hw₂ : MemLp W 2 P) (hw₀ : ∀ᵐ ω ∂P, 0 ≤ W ω)
    (hwP : 0 < ∫ ω, W ω ∂P) (hd : ∀ᵐ ω ∂P, W ω ≠ 0 → Z 0 ω ∈ D)
    {w : Prior S → ℝ} (hw : Measurable w) (he : W =ᵐ[P] fun ω ↦ w (prior Z 0 ω))
    (T : ℝ → Lp ℝ 2 (μ.restrict D) →L[ℝ] Lp ℝ 2 (μ.restrict D))
    (hT : ∀ t, 0 < t → ∀ f, ∀ᵐ x ∂μ.restrict D,
      T t f x = ∫ y, K t (x,y) * f y ∂μ.restrict D) :
    ∃ h u : Lp ℝ 2 (μ.restrict D), h ≠ 0 ∧ u ≠ 0 ∧
        (∀ᵐ x ∂μ.restrict D, 0 ≤ h x) ∧ (∀ᵐ x ∂μ.restrict D, 0 ≤ u x) ∧
        ∀ t, 0 < t → (∫⁻ ω in window Z g (q t) 0, ENNReal.ofReal (W ω) ∂P).toReal =
          ⟪h, T t u⟫ := by
  obtain ⟨h,hh,hn,hp'⟩ := initial_density (hZ 0) (hl 0).map_eq hD hW hw₂ hw₀ hwP hd
  refine ⟨h,terminalOne _,hh,terminalOne_ne hh,hn,?_,fun t ht ↦ ?_⟩
  · filter_upwards [terminalOne_ae (μ.restrict D)] with x hx
    rw [hx]
    exact zero_le_one
  rw [hm.weighted hs hZ hl hg (q t) (hq t ht) ht.le hD (hK t ht) (hp t ht) hw he,
    hp' _ (price_meas (hK t ht) measurable_const)]
  exact price_pairing (h₂ t ht) (h₀ t ht) hn (hT t ht _)

#print axioms MarkovState.weighted
#print axioms MarkovState.pairing
end
end KiwiLean.P4a
