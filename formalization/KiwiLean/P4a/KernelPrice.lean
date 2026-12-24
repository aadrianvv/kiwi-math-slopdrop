import KiwiLean.P4a.MarkovWindow
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! Identify the conditional price of a surviving future with integration
against its two-endpoint density. Nonnegative tests need no extra moment
assumptions, including when weighting the entire past. -/
namespace KiwiLean.P4a
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section

variable {Ω S ι : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {μ ν : Measure S} {K : S × S → ℝ} {D : Set S}
    {f u v : S → ℝ≥0∞}

def price (ν : Measure S) (K : S × S → ℝ) (f : S → ℝ≥0∞) (x : S) :=
  ∫⁻ y, ENNReal.ofReal (K (x,y)) * f y ∂ν

theorem price_meas [SFinite ν] (hK : Measurable K) (hf : Measurable f) :
    Measurable (price ν K f) :=
  (hK.ennreal_ofReal.mul (hf.comp measurable_snd)).lintegral_prod_right'

theorem equal_price [IsFiniteMeasure μ] (hu : Measurable u) (hv : Measurable v)
    (h : ∀ a : S → ℝ≥0∞, Measurable a →
      (∫⁻ x, a x * u x ∂μ) = ∫⁻ x, a x * v x ∂μ) : u =ᵐ[μ] v := by
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hu hv
  intro A hA _
  have he := h (A.indicator (fun _ ↦ 1)) (measurable_const.indicator hA)
  simpa only [← indicator_mul_left,one_mul,lintegral_indicator hA] using he

theorem price_pair [IsFiniteMeasure ν] {X Y : Ω → S}
    (hX : Measurable X) (hY : Measurable Y) (hK : Measurable K)
    (hp : P.map (fun ω ↦ (X ω,Y ω)) =
      (ν.prod ν).withDensity (fun p ↦ ENNReal.ofReal (K p)))
    (hu : Measurable u) (hf : Measurable f) :
    (∫⁻ ω, u (X ω) * f (Y ω) ∂P) = ∫⁻ x, u x * price ν K f x ∂ν := by
  have ha : Measurable (fun z : S × S ↦ u z.1 * f z.2) :=
    (hu.comp measurable_fst).mul (hf.comp measurable_snd)
  rw [← lintegral_map ha (hX.prodMk hY),hp,
    lintegral_withDensity_eq_lintegral_mul _ hK.ennreal_ofReal ha,
    lintegral_prod _ (hK.ennreal_ofReal.mul ha).aemeasurable]
  apply lintegral_congr
  intro x
  have hx : Measurable (fun y ↦ ENNReal.ofReal (K (x,y)) * f y) :=
    (hK.ennreal_ofReal.comp measurable_prodMk_left).mul hf
  rw [price,← lintegral_const_mul _ hx]
  exact lintegral_congr fun y ↦ mul_left_comm _ _ _

variable [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [Add S] [MeasurableAdd₂ S]
    [Countable ι] {Z : ℝ → Ω → S} {g : S → ℝ}

theorem MarkovState.priced (hm : MarkovState Z P) (hs : StationaryState Z P)
    (hZ : ∀ t, Measurable (Z t)) (hl : ∀ s, HasLaw (Z s) μ P) (hg : Measurable g)
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) {t : ℝ} (ht : 0 ≤ t)
    (hD : MeasurableSet D) (hK : Measurable K)
    (hp : (P.restrict (window Z g q 0)).map (fun ω ↦ (Z 0 ω,Z t ω)) =
      ((μ.restrict D).prod (μ.restrict D)).withDensity (fun p ↦ ENNReal.ofReal (K p)))
    (hf : Measurable f) (s : ℝ) {W : Prior S → ℝ≥0∞} (hW : Measurable W) :
    (∫⁻ ω in window Z g q s, W (prior Z s ω) * f (Z (s+t) ω) ∂P) =
      ∫⁻ ω, W (prior Z s ω) * D.indicator (price (μ.restrict D) K f) (Z s ω) ∂P := by
  obtain ⟨k,hk,h⟩ := hm.killed hs hZ hg q hq ht hf
  have he : k =ᵐ[μ] D.indicator (price (μ.restrict D) K f) := by
    refine equal_price hk ((price_meas hK hf).indicator hD) fun a ha ↦ ?_
    have h₀ := h 0 (fun z ↦ a (z ⟨0,mem_Iic.mpr le_rfl⟩))
      (ha.comp (measurable_pi_apply _))
    simp only [prior,zero_add] at h₀
    have ha' : Measurable (fun x ↦ a x * k x) := ha.mul hk
    have hl' := lintegral_map (μ := P) ha' (hZ 0)
    rw [(hl 0).map_eq] at hl'
    rw [hl',← h₀,price_pair (hZ 0) (hZ t) hK hp ha hf]
    simp only [← indicator_mul_right,lintegral_indicator hD]
  rw [h s W hW]
  have he' : k =ᵐ[P.map (Z s)] D.indicator (price (μ.restrict D) K f) := by
    rw [(hl s).map_eq]; exact he
  exact lintegral_congr_ae (EventuallyEq.rfl.mul (ae_of_ae_map (hl s).aemeasurable he'))

#print axioms price_pair
#print axioms MarkovState.priced
end
end KiwiLean.P4a
