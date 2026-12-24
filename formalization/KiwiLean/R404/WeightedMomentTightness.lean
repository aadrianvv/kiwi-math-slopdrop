import KiwiLean.R404.WeightedMomentDeterminate
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Compactness for the volume-weighted moment family uses only the
mass and the first moment. Finite-measure Prokhorov avoids artificial
normalization to probabilities and includes the zero measure. -/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Classical Real BigOperators Topology

namespace KiwiLean.R404

def momentCompactBall (n : ℕ) : Set ℝ := closedBall 0 ((n:ℝ)+1)

def momentCompactTail (C : ℝ) (n : ℕ) : ℝ≥0 := Real.toNNReal (2*C^2/((n:ℝ)+1))

def momentCompactSet (C : ℝ) : Set (FiniteMeasure ℝ) :=
  {μ | μ.mass ≤ Real.toNNReal C ∧ ∀ n, μ (momentCompactBall n)ᶜ ≤ momentCompactTail C n}

theorem isCompact_momentCompactSet (C : ℝ) : IsCompact (momentCompactSet C) := by
  apply isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le (Real.toNNReal C) ?_
    (fun _ => isCompact_closedBall _ _) (.inl inferInstance)
  have hNat : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    by simpa only [Function.comp_def,Nat.cast_succ] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have H := (tendsto_inv_atTop_zero.comp hNat).const_mul (2*C^2)
  have H' : Tendsto (fun n : ℕ => 2*C^2/((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using H
  change Tendsto (fun n : ℕ => Real.toNNReal (2*C^2/((n:ℝ)+1))) atTop (𝓝 0)
  simpa only [Real.toNNReal_zero,Function.comp_def] using
    (continuous_real_toNNReal.tendsto 0).comp H'

theorem FactorialMomentBudget.mem_momentCompactSet {μ : FiniteMeasure ℝ} {C : ℝ}
    (h : FactorialMomentBudget (μ:Measure ℝ) C) (hC : 0 ≤ C) :
    μ ∈ momentCompactSet C := by
  refine ⟨?_,?_⟩
  · have H := h.moment_le 0
    simp only [pow_zero,zero_add,pow_one,Nat.factorial_one,Nat.cast_one,mul_one,
      integral_const,smul_eq_mul,mul_one,FiniteMeasure.measureReal_eq_coe_coeFn] at H
    exact (NNReal.coe_le_coe).mp (by simpa only [FiniteMeasure.mass,Real.coe_toNNReal _ hC] using H)
  · intro n
    let r : ℝ := (n:ℝ)+1
    have hr : 0 < r := by dsimp [r]; positivity
    have hMeas : Measurable (fun x : ℝ => ENNReal.ofReal |x|) := by fun_prop
    have hSub : (momentCompactBall n)ᶜ ⊆ {x | ENNReal.ofReal r ≤ ENNReal.ofReal |x|} := by
      intro x hx
      have H : r < |x| := by
        simpa only [momentCompactBall,mem_compl_iff,mem_closedBall,dist_zero_right,Real.norm_eq_abs,
          not_le,r] using hx
      exact ENNReal.ofReal_le_ofReal H.le
    have hInt : (∫⁻ x, ENNReal.ofReal |x| ∂(μ:Measure ℝ)) ≤ ENNReal.ofReal (2*C^2) := by
      have H : (∫⁻ x, ENNReal.ofReal |x| ∂(μ:Measure ℝ)) =
          ∫⁻ x, ENNReal.ofReal x ∂(μ:Measure ℝ) :=
        lintegral_congr_ae (h.nonnegative.mono (fun x hx => by simp only [abs_of_nonneg hx]))
      rw [H]
      have hI : Integrable (fun x : ℝ => x) (μ:Measure ℝ) := by
        simpa only [pow_one] using h.integrable_pow 1
      rw [← ofReal_integral_eq_lintegral_ofReal hI h.nonnegative]
      apply ENNReal.ofReal_le_ofReal
      have HH := h.moment_le 1
      norm_num only [pow_one,show (1:ℕ)+1=2 by norm_num,show (2:ℕ).factorial=2 by decide,
        Nat.cast_ofNat] at HH
      linarith only [HH]
    apply ENNReal.coe_le_coe.mp
    rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    change (μ:Measure ℝ) (momentCompactBall n)ᶜ ≤ ENNReal.ofReal (2*C^2/r)
    refine (measure_mono hSub).trans ((meas_ge_le_lintegral_div hMeas.aemeasurable
      ((ENNReal.ofReal_pos.mpr hr).ne') ENNReal.ofReal_ne_top).trans ?_)
    rw [ENNReal.ofReal_div_of_pos hr]
    exact ENNReal.div_le_div_right hInt _

#print axioms isCompact_momentCompactSet
#print axioms FactorialMomentBudget.mem_momentCompactSet

end KiwiLean.R404

