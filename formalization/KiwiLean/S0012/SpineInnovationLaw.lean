import KiwiLean.S0012.SpinePathProduct
import KiwiLean.S0012.GenerationMean
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! The genuine side-innovation probability law, a countable mixture of
actual iid child forests with size-biased offspring and uniform index. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section
variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

def innovationLaw (w : Tree→ℝ) (m : ℝ≥0∞) : Measure ℝ :=
  Measure.sum fun k : ℕ=>Measure.sum fun i : ℕ=>
    if i<k then (ν {k}/m) • (wholeForestLaw ν).map (sideWeight w k i) else 0

theorem innovationLaw_lintegral (w : Tree→ℝ) (hw : Measurable w) (m : ℝ≥0∞)
    (g : ℝ→ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ s,g s ∂innovationLaw ν w m=innovationMoment ν w m g := by
  unfold innovationLaw innovationMoment
  simp only [lintegral_sum_measure]
  apply tsum_congr
  intro k
  have E (i : ℕ) : (∫⁻ s,g s ∂(if i<k then (ν {k}/m) • (wholeForestLaw ν).map (sideWeight w k i) else 0)) =
      if i<k then ν {k}*((∫⁻ X,g (sideWeight w k i X) ∂wholeForestLaw ν)/m) else 0 := by
    by_cases h : i<k
    · simp only [h,ite_true,lintegral_smul_measure,smul_eq_mul]
      rw [lintegral_map hg (measurable_sideWeight w hw k i),div_eq_mul_inv,div_eq_mul_inv]
      ac_rfl
    · simp [h]
  simp_rw [E]
  rw [tsum_eq_sum (s:=Finset.range k)]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [Finset.mem_range.mp hi]
  · intro i hi
    simp [show ¬i<k from (fun h=>hi (Finset.mem_range.mpr h))]

theorem innovationLaw_probability (w : Tree→ℝ) (hw : Measurable w) (m : ℝ≥0∞)
    (hm : m≠0) (hmf : m≠∞) (hmean : offspringMean ν=m) :
    IsProbabilityMeasure (innovationLaw ν w m) := by
  constructor
  have H := innovationLaw_lintegral ν w hw m (fun _=>1) measurable_const
  have hp : (wholeForestLaw ν) Set.univ=1 := by unfold wholeForestLaw; exact measure_univ
  unfold innovationMoment at H
  simp only [lintegral_const,one_mul,hp,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at H
  simp_rw [div_eq_mul_inv,←mul_assoc] at H
  rw [ENNReal.tsum_mul_right] at H
  have E : ∑' k : ℕ,ν {k}*(k:ℝ≥0∞)=m := by
    rw [←hmean,offspringMean,lintegral_countable']
    exact tsum_congr fun k=>mul_comm _ _
  simp only [mul_one] at H
  rw [E,ENNReal.mul_inv_cancel hm hmf] at H
  exact H

theorem innovationLaw_nonnegative (w : Tree→ℝ) (hw : Measurable w) (hWp : ∀ T,0≤w T) (m : ℝ≥0∞) :
    ∀ᵐ s ∂innovationLaw ν w m,0≤s := by
  let f (s : ℝ) : ℝ≥0∞ := if s<0 then 1 else 0
  have hf : Measurable f := measurable_const.ite (measurableSet_lt measurable_id measurable_const) measurable_const
  have H : ∫⁻ s,f s ∂innovationLaw ν w m=0 := by
    rw [innovationLaw_lintegral ν w hw m f hf]
    unfold innovationMoment
    have e (k i : ℕ) (X : ℕ→Tree) : f (sideWeight w k i X)=0 := by
      have h : 0≤sideWeight w k i X := Finset.sum_nonneg fun j _=>hWp _
      simp [f,not_lt.mpr h]
    simp [e]
  have z := (lintegral_eq_zero_iff hf).mp H
  filter_upwards [z] with s hs
  by_contra! h
  simp [f,h] at hs

#print axioms innovationLaw_lintegral
#print axioms innovationLaw_probability
#print axioms innovationLaw_nonnegative
end
end KiwiLean.S0012
