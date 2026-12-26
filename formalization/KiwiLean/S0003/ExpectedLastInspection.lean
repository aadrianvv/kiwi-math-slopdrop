import KiwiLean.S0003.OccupationRenewal
import KiwiLean.S0003.MeasurableInspectionClock
/-! Genuine finite-time last-inspection renewal for an arbitrary finite
initial path law and bounded signed terminal observable. After conditioning
only the terminal observable is replaced by the free transition. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set MeasureTheory Real Filter
open scoped ENNReal Interval

theorem expected_last_inspection {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsFiniteMeasure μ]
    {T n:ℝ} (t0:0≤T) (nn:0≤n) (q:ℝ→Ω→ℝ) (qm:Measurable (Function.uncurry q))
    (qr:∀s ω,q s ω∈Icc (0:ℝ) 1) (f:Ω→ℝ) (fm:Measurable f) {C:ℝ} (fb:∀ω,|f ω|≤C) :
    (∫ω,Real.exp (-n*inspectionClock q T ω)*f ω ∂μ)=
      Real.exp (-n*T)*(∫ω,f ω ∂μ)+
       ∫s in Ioc (0:ℝ) T,n*Real.exp (-n*(T-s))*
         (∫ω,(1-q s ω)*Real.exp (-n*inspectionClock q s ω)*f ω ∂μ) := by
  let V:=volume.restrict (Ioc (0:ℝ) T)
  let : IsFiniteMeasure V := isFiniteMeasure_restrict.mpr
    ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
  let W:ℝ×Ω→ℝ:=fun z=>n*(1-q z.1 z.2)*exp (-n*max 0 (T-z.1))*
    exp (-n*inspectionClock q z.1 z.2)*f z.2
  have times:Measurable (fun z:ℝ×Ω=>max 0 (T-z.1)):=measurable_const.max (measurable_const.sub measurable_fst)
  have wm:Measurable W:=((measurable_const.mul (measurable_const.sub qm)).mul
    ((measurable_const.mul times).exp)).mul
    ((measurable_const.mul (inspectionClock_measurable q qm)).exp) |>.mul (fm.comp measurable_snd)
  have soft (s:ℝ)(ω:Ω):exp (-n*inspectionClock q s ω)≤1:=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr nn)
      (inspectionClock_nonneg q (fun t w=>(qr t w).1) s ω))
  have untimed (s:ℝ):exp (-n*max 0 (T-s))≤1:=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr nn) (le_max_left _ _))
  have wi:Integrable W (V.prod μ):=by
    apply (integrable_const (n*C)).mono' wm.aestronglyMeasurable
    filter_upwards with z
    dsimp only [W]
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg nn,
      abs_of_nonneg (sub_nonneg.mpr (qr z.1 z.2).2),abs_of_pos (exp_pos _),abs_of_pos (exp_pos _)]
    calc
      _ ≤ n*1*1*1*C := by
        gcongr
        · linarith [(qr z.1 z.2).1]
        · exact untimed _
        · exact soft _ _
        · exact fb _
      _ = _ := by ring
  have fi:Integrable f μ:=(integrable_const C).mono' fm.aestronglyMeasurable (ae_of_all _ (fun ω=>by
    simpa only [Real.norm_eq_abs] using fb ω))
  have qi (ω:Ω)(s:ℝ):IntervalIntegrable (fun u=>q u ω) volume 0 s:=by
    rw [intervalIntegrable_iff]
    apply (integrableOn_const (C:=(1:ℝ)) ((measure_mono uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top).ne).mono'
      (qm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    filter_upwards with u
    change ‖q u ω‖ ≤ 1
    simpa only [Real.norm_eq_abs,abs_of_nonneg (qr u ω).1] using (qr u ω).2
  have read (ω:Ω):exp (-n*inspectionClock q T ω)*f ω=exp (-n*T)*f ω+∫s,W (s,ω) ∂V:=by
    have ode:=pathwise_last_inspection n T (fun s=>q s ω) (qi ω)
    change exp (-n*(∫u in (0:ℝ)..T,q u ω))=exp (-n*T)+
       ∫s in (0:ℝ)..T,n*(1-q s ω)*exp (-n*(T-s))*exp (-n*(∫u in (0:ℝ)..s,q u ω)) at ode
    rw [inspectionClock_interval q t0 ω,intervalIntegral.integral_of_le t0] at ode
    rw [ode,add_mul,←integral_mul_const]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    dsimp only [W]
    rw [max_eq_right (sub_nonneg.mpr hs.2),inspectionClock_interval q hs.1.le ω]
  rw [integral_congr_ae (ae_of_all _ read),integral_add (fi.const_mul _) wi.integral_prod_right,
    integral_const_mul,←integral_integral_swap wi]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  change (∫ω,W (s,ω) ∂μ)=(n*Real.exp (-n*(T-s)))*(∫ω,(1-q s ω)*Real.exp (-n*inspectionClock q s ω)*f ω ∂μ)
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  dsimp only [W]
  rw [max_eq_right (sub_nonneg.mpr hs.2)]
  ring

#print axioms expected_last_inspection
end KiwiLean.S0003
