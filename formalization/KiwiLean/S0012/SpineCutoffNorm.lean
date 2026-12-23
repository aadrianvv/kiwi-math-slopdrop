import KiwiLean.S0012.SpineL2Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.L2Space

/-! Exact real L² norms of normalized cutoff indicators and the
Cauchy--Schwarz bound for the mean on a measurable subset. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]

theorem real_L2_product_bound (Q : Measure Ω) (f g : Ω→ℝ)
    (hf : MemLp f 2 Q) (hg : MemLp g 2 Q) :
    |∫ T,f T*g T ∂Q|≤lpNorm f 2 Q*lpNorm g 2 Q := by
  let F:=hf.toLp f
  let G:=hg.toLp g
  have E : (∫ T,f T*g T ∂Q)=inner ℝ F G := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with T ht hs
    rw [Real.inner_apply,ht,hs]
  rw [E,←toReal_eLpNorm,←toReal_eLpNorm,←MeasureTheory.Lp.norm_toLp f hf,←MeasureTheory.Lp.norm_toLp g hg]
  exact abs_real_inner_le_norm F G

theorem real_L2_indicator_norm (Q : Measure Ω) [IsProbabilityMeasure Q]
    (D : Set Ω) (hD : MeasurableSet D) :
    let i := D.indicator (fun _=>(1:ℝ))
    MemLp i 2 Q ∧ lpNorm i 2 Q=Real.sqrt (Q.real D) := by
  dsimp only
  let i := D.indicator (fun _=>(1:ℝ))
  have hi : MemLp i 2 Q := memLp_indicator_const _ hD.nullMeasurableSet 1 (Or.inr (measure_ne_top Q D))
  refine ⟨hi,?_⟩
  have e (T : Ω) : ENNReal.ofReal ((i T)^2)=D.indicator (fun _=>(1:ℝ≥0∞)) T := by
    by_cases h : T∈D <;> simp [i,h]
  have H := real_L2norm_sq Q i hi
  simp_rw [e] at H
  rw [lintegral_indicator hD,lintegral_const,Measure.restrict_apply_univ,one_mul] at H
  have nn : 0≤Q.real D := measureReal_nonneg
  have hsq : (lpNorm i 2 Q)^2=(Real.sqrt (Q.real D))^2 := H.trans (Real.sq_sqrt nn).symm
  nlinarith [lpNorm_nonneg (f:=i) (p:=2) (μ:=Q),Real.sqrt_nonneg (Q.real D)]

theorem real_L2_cutoff_mean (Q : Measure Ω) [IsProbabilityMeasure Q]
    (D : Set Ω) (hD : MeasurableSet D) (f : Ω→ℝ) (hf : MemLp f 2 Q) :
    |∫ T,D.indicator f T ∂Q|≤Real.sqrt (Q.real D)*lpNorm f 2 Q := by
  obtain ⟨hi,hN⟩:=real_L2_indicator_norm Q D hD
  have E (T : Ω) : D.indicator f T=(D.indicator (fun _=>(1:ℝ)) T)*f T := by
    by_cases h : T∈D <;> simp [h]
  simp_rw [E]
  exact (real_L2_product_bound Q _ f hi hf).trans_eq (by rw [hN])

#print axioms real_L2_product_bound
#print axioms real_L2_indicator_norm
#print axioms real_L2_cutoff_mean
end
end KiwiLean.S0012
