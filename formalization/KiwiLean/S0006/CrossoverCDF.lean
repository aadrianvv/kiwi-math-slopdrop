import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Algebra.Order.Field

/-! Exact probability comparison between the Gaussian and normalized
inverse-Gram statistics. This lemma makes no continuity assumption on a
limit law; the threshold sandwich can be used at every continuity point. -/
namespace KiwiLean.S0006
open MeasureTheory Set
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω]

theorem sublevel_perturbation_bound (μ : Measure Ω) (X Y : Ω → ℝ)
    (hX : Measurable X) (hY : Measurable Y) (t ε : ℝ) (hε : 0<ε) :
    μ {w | X w≤t} ≤ μ {w | Y w≤t+ε} +
      (∫⁻ w, ENNReal.ofReal |X w-Y w| ∂μ) / ENNReal.ofReal ε := by
  have hsubset : {w | X w≤t} ⊆ {w | Y w≤t+ε} ∪ {w | ε≤|X w-Y w|} := by
    intro w hw
    by_cases h : Y w≤t+ε
    · exact Or.inl h
    · right
      have hh : ε≤Y w-X w := by dsimp at hw; linarith
      exact hh.trans (by linarith [neg_le_abs (X w-Y w)])
  have hMarkov := meas_ge_le_lintegral_div (μ:=μ)
    (f:=fun w => ENNReal.ofReal |X w-Y w|)
    (by fun_prop : AEMeasurable (fun w => ENNReal.ofReal |X w-Y w|) μ) (ENNReal.ofReal_ne_zero_iff.mpr hε) ENNReal.ofReal_ne_top
  have he : {w | ε≤|X w-Y w|} = {w | ENNReal.ofReal ε≤ENNReal.ofReal |X w-Y w|} := by
    ext w
    exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).symm
  calc
    _ ≤ μ ({w | Y w≤t+ε} ∪ {w | ε≤|X w-Y w|}) := measure_mono hsubset
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := by gcongr; rw [he]; exact hMarkov

/-- Complementary lower cdf inequality, in a form that avoids subtracting
infinite extended-real measures. -/
theorem sublevel_perturbation_reverse (μ : Measure Ω) (X Y : Ω → ℝ)
    (hX : Measurable X) (hY : Measurable Y) (t ε : ℝ) (hε : 0<ε) :
    μ {w | Y w≤t-ε} ≤ μ {w | X w≤t} +
      (∫⁻ w, ENNReal.ofReal |X w-Y w| ∂μ) / ENNReal.ofReal ε := by
  have H := sublevel_perturbation_bound μ Y X hY hX (t-ε) ε hε
  simpa only [sub_add_cancel,abs_sub_comm] using H

/-- The normalized threshold of the inverse-Gram statistic. -/
theorem normalized_threshold_proportional {n k κ : ℝ} (hn : n≠0) (hk : k≠0) (hκ : κ≠0) :
    (n-k)/(2*κ*k) = (1-k/n)/(2*κ*(k/n)) := by
  field_simp [hn,hk,hκ]

theorem normalized_threshold_small_codim {n k lam : ℝ} (hn : n≠0) (hk : k≠0) (hlam : lam≠0)
    (hd : n-k≠0) :
    (n-k)/(2*(lam*(n-k)/n)*k) = 1/(2*lam*(k/n)) := by
  field_simp [hn,hk,hlam,hd]

theorem normalized_threshold_fixed_codim {n k d lam : ℝ} (hn : n≠0) (hk : k≠0) (hlam : lam≠0) :
    d/(2*(lam/n)*k) = d/(2*lam*(k/n)) := by
  field_simp [hn,hk,hlam]

#print axioms sublevel_perturbation_bound
end KiwiLean.S0006
