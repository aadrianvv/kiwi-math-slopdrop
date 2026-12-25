import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A fresh uniform level turns a Lipschitz ramp of the true minimum
into a Borel rectangle test. The mark A may use all original data and
need not be independent of the minimum. The base measure may be any
finite (possibly retained/subprobability) measure. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Real Filter
open scoped ENNReal Topology

def minRamp (δ x:ℝ):ℝ:=max 0 (min 1 (x/δ))
theorem minRamp_nonneg (δ x:ℝ):0≤minRamp δ x:=le_max_left _ _
theorem minRamp_le_one (δ x:ℝ):minRamp δ x≤1:=max_le (by norm_num) (min_le_left _ _)
theorem minRamp_zero {δ x:ℝ}(dp:0<δ)(xn:x≤0):minRamp δ x=0:=by
  unfold minRamp
  exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg xn dp.le))
theorem minRamp_one {δ x:ℝ}(dp:0<δ)(h:δ≤x):minRamp δ x=1:=by
  unfold minRamp
  rw [min_eq_left ((one_le_div dp).mpr h),max_eq_right (by norm_num)]

theorem minRamp_meas (δ:ℝ):Measurable (minRamp δ):=by unfold minRamp;fun_prop

def freshRampLevel : Measure ℝ:=volume.restrict (Ioc 0 1)
instance : IsProbabilityMeasure freshRampLevel:=by
  constructor
  simp [freshRampLevel,Real.volume_Ioc]

theorem freshRampLevel_price {c:ℝ}(_c0:0≤c)(c1:c≤1):freshRampLevel (Iic c)=ENNReal.ofReal c:=by
  unfold freshRampLevel
  rw [Measure.restrict_apply measurableSet_Iic]
  have E:Iic c ∩ Ioc 0 1=Ioc 0 c:=by
    ext x;constructor
    · rintro ⟨hx,h⟩;exact ⟨h.1,hx⟩
    · intro h;exact ⟨h.2,⟨h.1,h.2.trans c1⟩⟩
  rw [E,Real.volume_Ioc,sub_zero]

def rampAccept {Ω:Type*}(δ:ℝ)(A:Set Ω)(H:Ω→ℝ):Set (Ω×ℝ) :=
  {z|z.1∈A ∧ z.2≤minRamp δ (H z.1)}

theorem randomized_ramp_integral {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)
    [IsFiniteMeasure μ](δ:ℝ)(A:Set Ω)(ma:MeasurableSet A)(H:Ω→ℝ)(mh:Measurable H):
    (μ.prod freshRampLevel).real (rampAccept δ A H)=
      ∫ x in A,minRamp δ (H x) ∂μ:=by
  let R:=fun x=>minRamp δ (H x)
  have mr:Measurable R:=(minRamp_meas δ).comp mh
  have me:MeasurableSet (rampAccept δ A H):=
    (ma.preimage measurable_fst).inter (measurableSet_le measurable_snd (mr.comp measurable_fst))
  have L:(μ.prod freshRampLevel) (rampAccept δ A H)=∫⁻x in A,ENNReal.ofReal (R x) ∂μ:=by
    rw [Measure.prod_apply me,←lintegral_indicator ma]
    apply lintegral_congr_ae;apply ae_of_all;intro x
    by_cases h:x∈A
    · rw [indicator_of_mem h]
      have E:Prod.mk x ⁻¹' rampAccept δ A H=Iic (R x):=by
        ext u;change (x∈A ∧ u≤R x) ↔ u≤R x;simp [h]
      change freshRampLevel (Prod.mk x ⁻¹' rampAccept δ A H)=_
      rw [E];exact freshRampLevel_price (minRamp_nonneg _ _) (minRamp_le_one _ _)
    · rw [indicator_of_notMem h]
      have E:Prod.mk x ⁻¹' rampAccept δ A H=∅:=by
        ext u;change (x∈A ∧ u≤R x) ↔ False;simp [h]
      change freshRampLevel (Prod.mk x ⁻¹' rampAccept δ A H)=_
      rw [E,measure_empty]
  change ((μ.prod freshRampLevel) (rampAccept δ A H)).toReal=_
  rw [L,←integral_toReal (μ:=μ.restrict A) (f:=fun x=>ENNReal.ofReal (R x))
    (ENNReal.measurable_ofReal.comp mr).aemeasurable]
  · apply integral_congr_ae;apply ae_of_all;intro x
    exact ENNReal.toReal_ofReal (minRamp_nonneg _ _)
  · exact ae_of_all _ (fun _=>ENNReal.ofReal_ne_top.lt_top)

theorem ramp_integrable {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (δ:ℝ)(H:Ω→ℝ)(mh:Measurable H):Integrable (fun x=>minRamp δ (H x)) μ:=by
  apply (integrable_const (1:ℝ)).mono ((minRamp_meas δ).comp mh).aestronglyMeasurable
  apply ae_of_all;intro x
  change ‖minRamp δ (H x)‖≤‖(1:ℝ)‖
  rw [Real.norm_of_nonneg (minRamp_nonneg _ _),Real.norm_eq_abs,abs_one]
  exact minRamp_le_one _ _

theorem marked_indicator_integral {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (A E:Set Ω)(mE:MeasurableSet E):
    (∫ x in A,E.indicator (fun _=> (1:ℝ)) x ∂μ)=μ.real (A∩E):=by
  rw [integral_indicator mE,integral_const,smul_eq_mul,mul_one,Measure.restrict_restrict mE]
  simp only [measureReal_def,Measure.restrict_apply_univ,Set.inter_comm]

theorem randomized_ramp_bounds {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    {δ:ℝ}(dp:0<δ)(A:Set Ω)(ma:MeasurableSet A)(H:Ω→ℝ)(mh:Measurable H):
    μ.real (A∩{x|δ≤H x}) ≤ (μ.prod freshRampLevel).real (rampAccept δ A H) ∧
    (μ.prod freshRampLevel).real (rampAccept δ A H) ≤ μ.real (A∩{x|0≤H x}) ∧
    μ.real (A∩{x|0≤H x})-(μ.prod freshRampLevel).real (rampAccept δ A H)≤
      μ.real (A∩{x| |H x|≤δ}):=by
  let E:Set Ω:={x|δ≤H x}
  let F:Set Ω:={x|0≤H x}
  let B:Set Ω:={x| |H x|≤δ}
  have me:MeasurableSet E:=measurableSet_le measurable_const mh
  have mf:MeasurableSet F:=measurableSet_le measurable_const mh
  have mb:MeasurableSet B:=measurableSet_le (continuous_abs.measurable.comp mh) measurable_const
  have I:Integrable (fun x=>minRamp δ (H x)) (μ.restrict A):=ramp_integrable _ _ _ mh
  have EI:Integrable (E.indicator (fun _=> (1:ℝ))) (μ.restrict A):=(integrable_const _).indicator me
  have FI:Integrable (F.indicator (fun _=> (1:ℝ))) (μ.restrict A):=(integrable_const _).indicator mf
  have BI:Integrable (B.indicator (fun _=> (1:ℝ))) (μ.restrict A):=(integrable_const _).indicator mb
  rw [randomized_ramp_integral μ δ A ma H mh,←marked_indicator_integral μ A E me,
    ←marked_indicator_integral μ A F mf,←marked_indicator_integral μ A B mb]
  refine ⟨integral_mono EI I (fun x=>?_ ),integral_mono I FI (fun x=>?_ ),?_⟩
  · by_cases h:x∈E
    · rw [indicator_of_mem h,minRamp_one dp h]
    · rw [indicator_of_notMem h];exact minRamp_nonneg _ _
  · by_cases h:x∈F
    · rw [indicator_of_mem h];exact minRamp_le_one _ _
    · rw [indicator_of_notMem h,minRamp_zero dp (le_of_not_ge h)]
  · rw [←integral_sub FI I]
    apply integral_mono (FI.sub I) BI
    intro x
    change F.indicator (fun _=> (1:ℝ)) x-minRamp δ (H x)≤B.indicator (fun _=> (1:ℝ)) x
    by_cases hf:x∈F
    · by_cases hb:x∈B
      · rw [indicator_of_mem hf,indicator_of_mem hb]
        linarith only [minRamp_nonneg δ (H x)]
      · rw [indicator_of_mem hf,indicator_of_notMem hb]
        have H0:0≤H x:=hf
        have hδ:δ≤H x:=by
          change ¬ |H x|≤δ at hb;rw [abs_of_nonneg H0] at hb;exact le_of_lt (not_le.mp hb)
        rw [minRamp_one dp hδ];norm_num
    · rw [indicator_of_notMem hf,minRamp_zero dp (le_of_not_ge hf),sub_zero]
      exact indicator_nonneg (fun _ _=>by norm_num) _

#print axioms randomized_ramp_integral
#print axioms randomized_ramp_bounds
end KiwiLean.R007.Gaussian
