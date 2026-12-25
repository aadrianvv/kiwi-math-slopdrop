import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! Genuine moving half-open area windows and the limiting Gaussian
density. Includes arbitrary moving centers, widths and approximating
measures, not just fixed Gaussian windows or pointwise CDF claims. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.PartitionCurtiss
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

theorem nonatomic_left_continuous (ν:Measure ℝ) [IsFiniteMeasure ν] [NullSingletonClass ν] (a:ℝ):
    ContinuousAt (fun x:ℝ=>ν.real (Iio x)) a:=by
  have int:IntegrableOn (fun _:ℝ=>(1:ℝ)) (Iio (a+1)) ν:=(integrable_const _).integrableOn
  have H:=int.continuousOn_Iic_primitive_Iio.continuousAt (Iic_mem_nhds (show a<a+1 by linarith))
  simpa only[setIntegral_const,smul_eq_mul,mul_one] using H

theorem moving_left_price {ι:Type*} {l:Filter ι}
    (μ:ι→ProbabilityMeasure ℝ)(ν:ProbabilityMeasure ℝ) [NullSingletonClass (ν:Measure ℝ)]
    (weak:Tendsto μ l (𝓝 ν))(q:ι→ℝ){a:ℝ}(position:Tendsto q l (𝓝 a)):
    Tendsto (fun n=>(μ n:Measure ℝ).real (Iio (q n))) l (𝓝 ((ν:Measure ℝ).real (Iio a))):=by
  let G:=fun x:ℝ=>(ν:Measure ℝ).real (Iio x)
  have cont:ContinuousAt G a:=nonatomic_left_continuous _ _
  have near (x:ℝ):Tendsto (fun n=>(μ n:Measure ℝ).real (Iio x)) l (𝓝 (G x)):=by
    have H:=ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' weak
      (show (ν:Measure ℝ) (frontier (Iio x))=0 by rw[frontier_Iio];exact measure_singleton _)
    exact (ENNReal.continuousAt_toReal (measure_ne_top (ν:Measure ℝ) _)).tendsto.comp H
  apply tendsto_order.mpr
  constructor
  · intro y hy
    have e:∀ᶠ x in 𝓝[<] a,y<G x := (cont.tendsto.eventually_const_lt hy).filter_mono nhdsWithin_le_nhds
    have j : ∀ᶠ x in 𝓝[<] a,x<a := self_mem_nhdsWithin
    obtain ⟨x,hx,h⟩:=(Filter.Eventually.and j e).exists
    filter_upwards [position.eventually_const_lt hx,(near x).eventually_const_lt h] with n qh nh
    exact nh.trans_le (measureReal_mono (Iio_subset_Iio qh.le))
  · intro y hy
    have e:∀ᶠ x in 𝓝[>] a,G x<y := (cont.tendsto.eventually_lt_const hy).filter_mono nhdsWithin_le_nhds
    have j : ∀ᶠ x in 𝓝[>] a,a<x := self_mem_nhdsWithin
    obtain ⟨x,hx,h⟩:=(Filter.Eventually.and j e).exists
    filter_upwards [position.eventually_lt_const hx,(near x).eventually_lt_const h] with n qh nh
    exact (measureReal_mono (Iio_subset_Iio qh.le)).trans_lt nh

theorem window_as_difference (μ:Measure ℝ)[IsFiniteMeasure μ]{a b:ℝ}(ab:a≤b):
    μ.real (Ico a b)=μ.real (Iio b)-μ.real (Iio a):=by
  have eq:Ico a b=Iio b \ Iio a:=by ext x;simp only[mem_Ico,Set.mem_sdiff,mem_Iio,not_lt];tauto
  rw [eq,measureReal_sdiff (Iio_subset_Iio ab) measurableSet_Iio]

theorem moving_window_price {ι:Type*}{l:Filter ι}(μ:ι→ProbabilityMeasure ℝ)(ν:ProbabilityMeasure ℝ)
    [NullSingletonClass (ν:Measure ℝ)] (weak:Tendsto μ l (𝓝 ν))(s t:ι→ℝ)
    {a b:ℝ} (ab:a<b)(sa:Tendsto s l (𝓝 a))(tb:Tendsto t l (𝓝 b)):
    Tendsto (fun n=>(μ n:Measure ℝ).real (Ico (s n) (t n))) l (𝓝 ((ν:Measure ℝ).real (Ico a b))):=by
  rw [window_as_difference _ ab.le]
  apply ((moving_left_price μ ν weak t tb).sub (moving_left_price μ ν weak s sa)).congr'
  filter_upwards [sa.eventually_lt tb ab] with n hn
  exact (window_as_difference _ hn.le).symm

theorem one_sided_gaussian_density (m x:ℝ)(v:ℝ≥0)(vp:v≠0):
    Tendsto (fun δ:ℝ=>(gaussianReal m v).real (Ico x (x+δ))/δ) (𝓝[>] 0) (𝓝 (gaussianPDFReal m v x)):=by
  let f:=gaussianPDFReal m v
  have Cf:Continuous f:=by unfold f gaussianPDFReal;fun_prop
  have D:HasDerivAt (fun u:ℝ=>∫y in x..u,f y) (f x) x:=
    intervalIntegral.integral_hasDerivAt_right (Cf.intervalIntegrable _ _) (Cf.stronglyMeasurableAtFilter _ _) Cf.continuousAt
  apply D.tendsto_slope_zero_right.congr'
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0:ℝ),0<δ)] with δ hd
  change 0<δ at hd
  rw [measureReal_def,gaussianReal_apply_eq_integral _ vp _,ENNReal.toReal_ofReal (integral_nonneg (fun z=>gaussianPDFReal_nonneg m v z))]
  rw [intervalIntegral.integral_same,sub_zero,intervalIntegral.integral_of_le (by linarith : x≤x+δ),
      integral_Ico_eq_integral_Ioc,smul_eq_mul]
  ring

#print axioms moving_window_price
#print axioms one_sided_gaussian_density
end KiwiLean.R007.PartitionCurtiss
