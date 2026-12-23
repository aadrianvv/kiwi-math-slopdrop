import KiwiLean.S0006.CrossoverCDF
import KiwiLean.S0006.CrossoverRandomThreshold

/-! The finite event inequalities in real-valued probability form. No
infinite measure or infinite error integral is silently converted to zero. -/
namespace KiwiLean.S0006
open MeasureTheory Set
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω]

theorem sublevel_perturbation_bound_real (μ : Measure Ω) [IsFiniteMeasure μ]
    (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y) (t ε : ℝ) (hε : 0<ε)
    (hfin : (∫⁻ w, ENNReal.ofReal |X w-Y w| ∂μ) ≠∞) :
    μ.real {w | X w≤t} ≤ μ.real {w | Y w≤t+ε} +
      (∫⁻ w, ENNReal.ofReal |X w-Y w| ∂μ).toReal / ε := by
  let e := ∫⁻ w, ENNReal.ofReal |X w-Y w| ∂μ
  have he : e / ENNReal.ofReal ε ≠∞ :=
    ENNReal.div_ne_top hfin (ENNReal.ofReal_ne_zero_iff.mpr hε)
  have h := sublevel_perturbation_bound μ X Y hX hY t ε hε
  have H := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _,he⟩) h
  rw [ENNReal.toReal_add (measure_ne_top μ _) he,ENNReal.toReal_div,
    ENNReal.toReal_ofReal hε.le] at H
  exact H

theorem sublevel_perturbation_reverse_real (μ : Measure Ω) [IsFiniteMeasure μ]
    (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y) (t ε : ℝ) (hε : 0<ε)
    (hfin : (∫⁻ w, ENNReal.ofReal |X w-Y w| ∂μ) ≠∞) :
    μ.real {w | Y w≤t-ε} ≤ μ.real {w | X w≤t} +
      (∫⁻ w, ENNReal.ofReal |X w-Y w| ∂μ).toReal / ε := by
  have hfin' : (∫⁻ w, ENNReal.ofReal |Y w-X w| ∂μ) ≠∞ := by simpa only [abs_sub_comm] using hfin
  simpa only [sub_add_cancel,abs_sub_comm] using
    sublevel_perturbation_bound_real μ Y X hY hX (t-ε) ε hε hfin'

theorem random_threshold_lower_real (μ : Measure Ω) [IsFiniteMeasure μ] (X Y : Ω → ℝ)
    (t δ : ℝ) :
    μ.real {w | t+δ≤Y w} ≤ μ.real {w | X w≤Y w} + μ.real {w | δ≤|X w-t|} := by
  have h := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _,measure_ne_top μ _⟩)
    (random_threshold_lower μ X Y t δ)
  rwa [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at h

theorem random_threshold_upper_real (μ : Measure Ω) [IsFiniteMeasure μ] (X Y : Ω → ℝ)
    (t δ : ℝ) :
    μ.real {w | X w≤Y w} ≤ μ.real {w | t-δ≤Y w} + μ.real {w | δ≤|X w-t|} := by
  have h := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _,measure_ne_top μ _⟩)
    (random_threshold_upper μ X Y t δ)
  rwa [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at h

#print axioms sublevel_perturbation_bound_real
#print axioms random_threshold_lower_real
end KiwiLean.S0006
