import KiwiLean.R007.ChosenPerronRectangles
import KiwiLean.R007.WhiteStripSpectrum
import KiwiLean.R007.FiniteReferenceScalar
import KiwiLean.R007.UniformPinBias
import KiwiLean.R007.QuantitativePinBalance
/-! An actual power saving in the physical cutoff, for the honest finite
Gaussian survival probability. No convergence rate of a discrete
strong approximation or exact-size local limit is asserted. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology

theorem finite_reference_power_saving {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ θ C β K : ℝ,0≤θ ∧ 0<C ∧ 0<β ∧ ∀ᶠ t in atTop,
      |exp (θ*t)*P.real {w | ∀ q : ℚ,J (interior t (grid t q)) w≤0}-C|≤K*exp (-β*t) := by
  obtain ⟨Ω',m,Q,hQ,I,L'⟩ := exists_family KiwiLean.P4a.Driving
  obtain ⟨T,k,θ,δ,A,f,g,h,hk,hl⟩ := causal_killed_asymptotic L'
  let a := fun t => exp (θ*t)
  let B := fun l r t => a t*P.real (freeGrid J t ∩ whiteBox J t l r)/independentPinMass l r
  have box := white_rectangle_prefactor_at law L' (chosen_perron_rectangles h hk hl)
  obtain ⟨C,cpos,lim⟩ := finite_reference_prefactor_at law box
  have F : Tendsto (fun t => a t*pinMass P J t 0) atTop (𝓝 C) := by
    simpa only [a,pinMass,zero_mul] using lim
  obtain ⟨M,bias⟩ := uniform_pin_bias (a:=a) (F:=pinMass P J) (B:=B) (fun _ => exp_pos _)
    (pinMass_mono J) (fun t x y u hu hu' => pinMass_pl law t hu (sub_nonneg.mpr hu') (by ring) x y)
    (fun t ht l r hr => priced_pin_box law ht θ l r hr) box
  obtain ⟨b,sp⟩ := white_strip_spectrum law L' h hk hl
  obtain ⟨q,hq,pq⟩ := gaussian_pin_linear
  have limB (e : ℝ) (he : e∈Ioc (0:ℝ) 1) : Tendsto (B 0 e) atTop (𝓝 (b e)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have d := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr h.decay))
    have step : Tendsto (fun t : ℝ => A*exp (-δ*t)/(gaussianReal 0 (1/2)).real (Icc 0 e)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,id_eq,mul_zero,zero_div] using (d.const_mul A).div_const ((gaussianReal 0 (1/2)).real (Icc 0 e))
    exact squeeze_zero' (Eventually.of_forall (fun t => norm_nonneg _))
      ((eventually_gt_atTop (0:ℝ)).mono (fun t ht => sp e he.1 t ht)) step
  have price : ∀ᶠ t in atTop, ∀ e∈Ioc (0:ℝ) 1, |B 0 e t-b e|≤(A/q)*exp (-δ*t)/e := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    intro e he
    have qe:=mul_pos hq he.1
    have lo:=pq e he
    refine (sp e he.1 t ht).trans ?_
    have H := div_le_div_of_nonneg_left (mul_nonneg h.bound.le (exp_pos _).le) qe lo
    exact H.trans_eq (by field_simp [hq.ne',he.1.ne'];ring)
  have E := quantitative_pin_balance h.decay F limB bias price
  refine ⟨θ,C,δ/2,2*M+A/q,h.rate,cpos,by linarith only [h.decay],?_⟩
  filter_upwards [E] with t ht
  simpa only [a,pinMass,zero_mul,show -(δ/2)*t = -δ*t/2 by ring] using ht
#print axioms finite_reference_power_saving
end KiwiLean.R007.Gaussian
