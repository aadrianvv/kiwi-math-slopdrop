import KiwiLean.R007.RawPinFactors
import KiwiLean.R007.RawSoftPinOrder
import KiwiLean.R007.NonnegativePinBand
import KiwiLean.R007.MarkSetGap
import KiwiLean.R007.ExteriorBoxMass
/-! The true finite white-noise sheet and the stationary field pinned in a
small positive exterior box differ by O(ε) times the unmarked survival mass,
uniformly in duration, nonnegative soft wall, monitoring set, and interior
raw mark. In particular endpoint marks need not be convex path functionals. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}

theorem raw_soft_pin_cost (law : ∀ z,HasLaw ⇑(J z) (gaussianReal 0 (‖z‖₊^2)) P) :
    ∃ C : ℝ, 0≤C ∧ ∀ {T e : ℝ}, 1≤T → 0<e → e≤1/2 →
    ∀ {ι κ : Type} [Countable κ] (t k : κ → ℝ), (∀ i,t i∈Icc 0 T) → (∀ i,0≤k i) →
    ∀ (u : ι → Driving), (∀ i,sheetSupported (Ioc 0 T) (u i)) →
    ∀ {F : Set (ι→ℝ)}, MeasurableSet F →
    let M := (fun w i => J (u i) w) ⁻¹' F
    let A := {w | ∀ i,J (interior T (t i)) w ≤ k i}
    let E := {w | ∀ i,J (load (t i)) w ≤ k i}
    let B := whiteBox J T 0 e
    let gap := P.real (M∩A)-P.real ((M∩E)∩B)/P.real B
    0≤gap ∧ gap≤C*e*P.real A := by
  obtain ⟨C,hC,H⟩ := nonnegative_pin_band law
  refine ⟨C,hC,?_⟩
  intro T e hT he he' ι κ _ t k ht hk u hu F mF M A E B gap
  let L := {w | ∀ i, J (interior T (t i)) w ≤ k i-e*boxWall T (t i)}
  have mm : MeasurableSet M := mF.preimage (Measurable.of_eval (fun i => eval_meas J _))
  have ml : MeasurableSet L := by
    simp only [L,ofPred_forall];exact MeasurableSet.iInter fun i => measurableSet_le (eval_meas J _) measurable_const
  have LA : L ⊆ A := by
    intro w h i
    exact (h i).trans (sub_le_self _ (mul_nonneg he.le (add_nonneg (exp_pos _).le (exp_pos _).le)))
  have bm : 0<P.real B := (white_box_mass law (zero_le_one.trans hT) 0 e).symm ▸ independentPinMass_pos he
  have ha := raw_soft_pin_factor law T 0 e t k u hu mF
  have hl := raw_soft_pin_factor law T 0 e t (fun i => k i-e*boxWall T (t i)) u hu mF
  have order := soft_pin_event_order (J:=J) (e:=e) t k ht
  have low : P.real (M∩L)*P.real B ≤ P.real ((M∩E)∩B) := by
    rw [←hl]
    apply ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
    filter_upwards [order] with w h
    intro s
    exact ⟨⟨s.1.1,(h.1 ⟨fun i => by simpa only [neg_mul,←sub_eq_add_neg] using s.1.2 i,s.2⟩).1⟩,s.2⟩
  have high : P.real ((M∩E)∩B) ≤ P.real (M∩A)*P.real B := by
    rw [←ha]
    apply ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
    filter_upwards [order] with w h
    intro s
    exact ⟨⟨s.1.1,fun i => by simpa only [zero_mul,add_zero] using (h.2 ⟨s.1.2,s.2⟩).1 i⟩,s.2⟩
  refine ⟨sub_nonneg.mpr ((div_le_iff₀ bm).mpr high),?_⟩
  exact ((sub_le_sub_left ((le_div_iff₀ bm).mpr low) _).trans (marked_set_gap (μ:=P) LA ml mm)).trans
    (H hT ⟨he.le,he'⟩ t k ht hk)
#print axioms raw_soft_pin_cost
end KiwiLean.R007.Gaussian
