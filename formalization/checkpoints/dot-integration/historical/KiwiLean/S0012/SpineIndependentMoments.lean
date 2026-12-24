import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Independent-sum identities for the truncated spine rank-one estimate.
The numerator is genuinely centered, and the denominator small-tail bound
uses a negative exponential moment rather than a second offspring moment. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω]

theorem centered_second_moment (P : Measure Ω) [IsProbabilityMeasure P] (I : Finset ι)
    (Y : ι→Ω→ℝ) (hLp : ∀ i∈I, MemLp (Y i) 2 P)
    (hI : iIndepFun Y P) (hMean : ∀ i∈I, ∫ ω,Y i ω ∂P=0) :
    ∫⁻ ω, ENNReal.ofReal ((∑ i∈I,Y i ω)^2) ∂P = ∑ i∈I, ∫⁻ ω, ENNReal.ofReal ((Y i ω)^2) ∂P := by
  have hsum : MemLp (∑ i∈I,Y i) 2 P := memLp_finsetSum' I hLp
  have meanSum : ∫ ω, (∑ i∈I,Y i) ω ∂P=0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum I (fun i hi => (hLp i hi).integrable (by norm_num))]
    exact Finset.sum_eq_zero hMean
  have H := IndepFun.variance_sum hLp (fun i _ j _ hne => hI.indepFun hne)
  rw [variance_of_integral_eq_zero hsum.aemeasurable meanSum] at H
  have e : ∑ i∈I, variance (Y i) P = ∑ i∈I, ∫ ω,(Y i ω)^2 ∂P := Finset.sum_congr rfl fun i hi =>
    variance_of_integral_eq_zero (hLp i hi).aemeasurable (hMean i hi)
  rw [e] at H
  simp only [Finset.sum_apply] at H
  have S (i : ι) (hi : i∈I) : ENNReal.ofReal (∫ ω,(Y i ω)^2 ∂P) = ∫⁻ ω,ENNReal.ofReal ((Y i ω)^2) ∂P :=
    ofReal_integral_eq_lintegral_ofReal (hLp i hi).integrable_sq (Eventually.of_forall fun _=>sq_nonneg _)
  calc
    _ = ENNReal.ofReal (∫ ω,(∑ i∈I,Y i ω)^2 ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal (by simpa only [Finset.sum_apply] using hsum.integrable_sq) (Eventually.of_forall fun _=>sq_nonneg _)).symm
    _ = ENNReal.ofReal (∑ i∈I,∫ ω,(Y i ω)^2 ∂P) := congrArg _ H
    _ = ∑ i∈I, ENNReal.ofReal (∫ ω,(Y i ω)^2 ∂P) := ENNReal.ofReal_sum_of_nonneg fun _ _=>integral_nonneg (fun _=>sq_nonneg _)
    _ = _ := Finset.sum_congr rfl S

/-- Genuine Chernoff lower-tail estimate for an independent finite sum,
expressed through the exact product of its negative-exponential moments. -/
theorem lower_denominator_tail (P : Measure Ω) (I : Finset ι) (W : ι→Ω→ℝ)
    (hW : ∀ i, Measurable (W i)) (hI : iIndepFun W P) (a : ℝ) :
    P {ω | ∑ i∈I,W i ω<a} ≤
      (∏ i∈I, ∫⁻ ω, ENNReal.ofReal (Real.exp (-W i ω)) ∂P)/ENNReal.ofReal (Real.exp (-a)) := by
  let E (i : ι) (ω : Ω) := ENNReal.ofReal (Real.exp (-W i ω))
  have he (i : ι) : Measurable (E i) := ((hW i).neg.exp).ennreal_ofReal
  have hE : iIndepFun E P := hI.comp (fun _ x => ENNReal.ofReal (Real.exp (-x))) (fun _ => by fun_prop)
  let F (ω : Ω) := ∏ i∈I,E i ω
  have hf : Measurable F := Finset.measurable_prod _ fun i _=>he i
  let ε := ENNReal.ofReal (Real.exp (-a))
  have sub : {ω | ∑ i∈I,W i ω<a}⊆{ω | ε≤F ω} := by
    intro ω hω
    have H : F ω=ENNReal.ofReal (Real.exp (-(∑ i∈I,W i ω))) := by
      unfold F E
      rw [← Finset.sum_neg_distrib,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _=>Real.exp_nonneg _)]
    change ε≤F ω
    rw [H]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hω.le))
  have H := (measure_mono sub).trans (meas_ge_le_lintegral_div hf.aemeasurable (ε:=ε) (by unfold ε; positivity) ENNReal.ofReal_ne_top)
  rwa [lintegral_prod_eq_prod_lintegral_of_indepFun I E hE he] at H

/-- Independent bad-denominator indicator factors exactly from the singled
out nonnegative weighted quadratic term. -/
theorem independent_bad_term (P : Measure Ω) (Y : Ω→ℝ≥0∞) (Z : Ω→ℝ)
    (hY : Measurable Y) (hZ : Measurable Z) (hI : IndepFun Y Z P) (a : ℝ) :
    ∫⁻ ω, (if Z ω<a then Y ω else 0) ∂P = (∫⁻ ω,Y ω ∂P)*P {ω|Z ω<a} := by
  let g (z : ℝ) : ℝ≥0∞ := if z<a then 1 else 0
  have hg : Measurable g := measurable_const.ite (measurableSet_lt measurable_id measurable_const) measurable_const
  have hInd := hI.comp measurable_id hg
  have H := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hY (hg.comp hZ) hInd
  have hg' : ∫⁻ ω, g (Z ω) ∂P = P {ω|Z ω<a} := by
    have E : (fun ω=>g (Z ω)) = {ω|Z ω<a}.indicator (fun _=>(1:ℝ≥0∞)) := by funext ω; simp [g,Set.indicator]
    rw [E,lintegral_indicator (measurableSet_lt hZ measurable_const),lintegral_const,Measure.restrict_apply_univ,one_mul]
  rw [hg'] at H
  convert H using 1
  funext ω; by_cases h : Z ω<a <;> simp [g,h]

#print axioms centered_second_moment
#print axioms lower_denominator_tail
#print axioms independent_bad_term
end
end KiwiLean.S0012
