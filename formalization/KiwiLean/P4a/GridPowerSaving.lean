import KiwiLean.P4a.BarrierGrid
import KiwiLean.P4a.MarkovPair
import KiwiLean.P4a.KernelAction
import KiwiLean.P4a.FlowExpansion

/-! The two analytic interfaces to the original survival asymptotic:
a positive flow for killed endpoint laws, and a single translated
past weight with no dependence on the positive horizon. -/
namespace KiwiLean.P4a
open Set MeasureTheory ProbabilityTheory Filter Real KiwiLean.P4b
open scoped ENNReal NNReal
noncomputable section

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure S} [IsProbabilityMeasure μ]
    [Add S] [MeasurableAdd₂ S] {Z : ℝ → Ω → S} {g : S → ℝ}
    {J : Paired →ₗᵢ[ℝ] (Lp ℝ 2 P)} {H : ℝ} {D : Set S}

theorem MarkovState.grid_power_saving (hm : MarkovState Z P) (hs : StationaryState Z P)
    (hZ : ∀ t, Measurable (Z t)) (hl : ∀ s, HasLaw (Z s) μ P) (hg : Measurable g)
    (F : FBM H) (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1)
    (hD : MeasurableSet D)
    {T : ℝ → Perron.Op (μ.restrict D)} {K : ℝ → S × S → ℝ}
    (ht : Perron.Flow T) (hk : ∀ t > 0, KernelAction (μ.restrict D) (K t) (T t))
    (h₂ : ∀ t > 0, MemLp (K t) 2 ((μ.restrict D).prod (μ.restrict D)))
    (hp : ∀ t > 0, (P.restrict (window Z g (grid t) 0)).map (fun ω ↦ (Z 0 ω,Z t ω)) =
      ((μ.restrict D).prod (μ.restrict D)).withDensity (fun p ↦ ENNReal.ofReal (K t p)))
    {w : Prior S → ℝ} (hw : Measurable w)
    (hw₂ : MemLp (fun ω ↦ w (prior Z 0 ω)) 2 P)
    (hw₀ : ∀ᵐ ω ∂P, 0 ≤ w (prior Z 0 ω))
    (hwP : 0 < ∫ ω, w (prior Z 0 ω) ∂P)
    (hd : ∀ᵐ ω ∂P, w (prior Z 0 ω) ≠ 0 → Z 0 ω ∈ D)
    (he : ∀ t > 0, P {ω |
      (∀ i, J (lampertiLoad h₀ h₁ (pastGrid i)) ω ≤ exp (-(H * pastGrid i))) ∧
      (∀ i, J (lampertiLoad h₀ h₁ (grid t i)) ω ≤ exp (-(H * grid t i)))} =
        ∫⁻ ω in window Z g (grid t) 0, ENNReal.ofReal (w (prior Z 0 ω)) ∂P) :
    PowerSaving (survivalProb F) H := by
  obtain ⟨x,y,hx,hy,hx',hy',ha⟩ := hm.pairing hs hZ hl hg grid
    (fun _ ht i ↦ (grid_mem ht.le i).1) hD K (fun t ht ↦ (hk t ht).meas)
    h₂ (fun t ht ↦ (hk t ht).nonneg) hp (hw.comp (prior_meas hZ 0))
    hw₂ hw₀ hwP hd hw EventuallyEq.rfl T
    (fun t ht f ↦ ((hk t ht).row f).mono fun _ hz ↦ hz.2)
  refine power_saving_of_flow F h₀ h₁ ht hx hy hx' hy' fun t ht' ↦ ?_
  rw [survival_grids F hJ h₀ h₁ ht'.le,Measure.real,he t ht']
  exact ha t ht'

#print axioms MarkovState.grid_power_saving
end
end KiwiLean.P4a
