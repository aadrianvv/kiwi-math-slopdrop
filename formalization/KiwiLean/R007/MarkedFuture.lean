import KiwiLean.P4a.MovingJensen
import KiwiLean.P4a.KernelPrice
/-! A future endpoint mark can depend on an entire countable observation family, not only on a terminal state or a rectangular threshold. Its same time-zero trace density prices the mark at every cut time, including against arbitrary bounded or unbounded nonnegative past information. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter KiwiLean.P4a KiwiLean.P4a.Moving
open scoped ENNReal
variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} {μ : Measure S} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
  [Add S] [MeasurableAdd₂ S] {Z : ℝ → Ω → S}
def afterMark {ι : Type} (Z : ℝ → Ω → S) (q : ι → ℝ) (s : ℝ) (A : Set (ι → S)) : Set Ω :=
  (fun w i => Z (s+q i) w) ⁻¹' A

theorem marked_future_price {ι : Type} [Countable ι] (hm : MarkovState Z P)
    (hs : StationaryState Z P) (hZ : ∀ t, Measurable (Z t)) (hl : ∀ t, HasLaw (Z t) μ P)
    (q : ι → ℝ) (hq : ∀ i, 0≤q i) {A : Set (ι → S)} (ha : MeasurableSet A) (s : ℝ)
    {W : Prior S → ℝ≥0∞} (hW : Measurable W) :
    let v := fun x => ENNReal.ofReal (density P (Z 0) μ (afterMark Z q 0 A) x)
    (∫⁻ w in afterMark Z q s A, W (prior Z s w) ∂P) =
      ∫⁻ w, W (prior Z s w) * v (Z s w) ∂P := by
  let v := fun x => ENNReal.ofReal (density P (Z 0) μ (afterMark Z q 0 A) x)
  have hv : Measurable v := density_meas.ennreal_ofReal
  have hp : (P.restrict (afterMark Z q 0 A)).map (Z 0) = μ.withDensity v :=
    traceLaw_eq (hZ 0) (by rw [(hl 0).map_eq])
  have ma (u : ℝ) : MeasurableSet (afterMark Z q u A) := (Measurable.of_eval (fun i => hZ (u+q i))) ha
  obtain ⟨k,hk,h⟩ := hm.future hs hZ q hq (measurable_const.indicator ha :
    Measurable (A.indicator (fun _ => (1:ℝ≥0∞))))
  have id' (u : ℝ) (U : Prior S → ℝ≥0∞) (hU : Measurable U) :
      (∫⁻ w in afterMark Z q u A, U (prior Z u w) ∂P) =
      ∫⁻ w, U (prior Z u w) * k (Z u w) ∂P := by
    refine Eq.trans ?_ (h u U hU)
    rw [← lintegral_indicator (ma u)]
    apply lintegral_congr
    intro w
    by_cases hw : w ∈ afterMark Z q u A
    · have hwa : (fun i => Z (u+q i) w) ∈ A := hw
      rw [indicator_of_mem hw,indicator_of_mem hwa,mul_one]
    · have hwa : (fun i => Z (u+q i) w) ∉ A := hw
      rw [indicator_of_notMem hw,indicator_of_notMem hwa,mul_zero]
  have eq : k =ᵐ[μ] v := by
    apply equal_price hk hv
    intro a ha'
    have k0 := id' 0 (fun z => a (z ⟨0,mem_Iic.mpr le_rfl⟩)) (ha'.comp (measurable_pi_apply _))
    simp only [prior,add_zero] at k0
    rw [← lintegral_map ha' (hZ 0),hp,lintegral_withDensity_eq_lintegral_mul _ hv ha'] at k0
    have H := lintegral_map (μ:=P) (ha'.mul hk) (hZ 0)
    rw [(hl 0).map_eq] at H
    exact H.trans (k0.symm.trans (lintegral_congr fun x => mul_comm _ _))
  rw [id' s W hW]
  have em : k =ᵐ[P.map (Z s)] v := by rw [(hl s).map_eq];exact eq
  exact lintegral_congr_ae (EventuallyEq.rfl.mul (ae_of_ae_map (hl s).aemeasurable em))
#print axioms marked_future_price
end KiwiLean.R007.Gaussian
