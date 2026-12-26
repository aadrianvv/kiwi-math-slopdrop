import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! A dominated convergence criterion for tail integrals on varying probability spaces. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped ENNReal Topology

namespace Tail
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def event (closed : Bool) (Y : Ω → ℝ) (t : ℝ) :=
  if closed then {w | t ≤ Y w} else {w | t < Y w}

lemma measurable_tail (P : Measure Ω) [IsProbabilityMeasure P]
    (closed : Bool) (Y : Ω → ℝ) :
    Measurable (fun t => P.real (event closed Y t)) := by
  apply Antitone.measurable
  intro t s h
  refine measureReal_mono ?_
  cases closed
  · exact fun _ e => lt_of_le_of_lt h e
  · exact fun _ e => h.trans e

lemma of_tail {closed : Bool} {Y : Ω → ℝ} (m : Measurable Y) (pos : ∀ w, 0 ≤ Y w)
    (tail : IntegrableOn (fun t => P.real (event closed Y t)) (Ioi 0)) :
    Integrable Y P ∧ (∫ w, Y w ∂P) = ∫ t in Ioi (0:ℝ), P.real (event closed Y t) := by
  have yp : 0 ≤ᵐ[P] Y := Eventually.of_forall pos
  have key : ∫⁻ w, ENNReal.ofReal (Y w) ∂P =
      ∫⁻ t in Ioi (0:ℝ), P (event closed Y t) := by
    cases closed
    · exact lintegral_eq_lintegral_meas_lt P yp m.aemeasurable
    · exact lintegral_eq_lintegral_meas_le P yp m.aemeasurable
  have hi : Integrable Y P := by
    refine ⟨m.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal yp).mpr ?_⟩
    rw [key]
    have h := tail.lintegral_lt_top
    simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)] using h
  refine ⟨hi, ?_⟩
  cases closed
  · exact hi.integral_eq_integral_meas_lt yp
  · exact hi.integral_eq_integral_meas_le yp

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]

theorem convergence {Q : ι → Measure Ω} [∀ i, IsProbabilityMeasure (Q i)] {Y : ι → Ω → ℝ} (m : ∀ i, Measurable (Y i)) (pos : ∀ i w, 0 ≤ Y i w)
    (closed : Bool) {F B : ℝ → ℝ}
    (bi : IntegrableOn B (Ioi 0))
    (bound : ∀ᶠ i in l, ∀ t > 0, (Q i).real (event closed (Y i) t) ≤ B t)
    (lim : ∀ t > 0, Tendsto (fun i => (Q i).real (event closed (Y i) t)) l (𝓝 (F t))) :
    (∀ᶠ i in l, Integrable (Y i) (Q i)) ∧
      Tendsto (fun i => ∫ w, Y i w ∂Q i) l (𝓝 (∫ t in Ioi (0:ℝ), F t)) := by
  let T (i : ι) (t : ℝ) := (Q i).real (event closed (Y i) t)
  have me (i : ι) : Measurable (T i) := measurable_tail (Q i) _ _
  have b : ∀ᶠ i in l, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ‖T i t‖ ≤ B t := by
    filter_upwards [bound] with i h
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (show 0 ≤ T i t from measureReal_nonneg)]
    exact h t ht
  have H := tendsto_integral_filter_of_dominated_convergence B
    (Eventually.of_forall fun i => (me i).aestronglyMeasurable) b bi
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => lim t ht)
  have he : ∀ᶠ i in l, Integrable (Y i) (Q i) ∧
      (∫ w, Y i w ∂Q i) = ∫ t in Ioi (0:ℝ), T i t := by
    filter_upwards [b] with i hi
    exact of_tail (closed := closed) (m i) (pos i) (bi.mono' (me i).aestronglyMeasurable hi)
  exact ⟨he.mono fun _ h => h.1, H.congr' (he.mono fun _ h => h.2.symm)⟩

end Tail
end KiwiLean.S0003
