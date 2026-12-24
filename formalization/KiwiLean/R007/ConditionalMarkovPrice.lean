import KiwiLean.R007.GaussianCellDisintegration
import Mathlib.MeasureTheory.Integral.MeanInequalities
/-! Transmit a local rare-event square-root estimate through a whole
Markov resampling step, not just an independent constant-law seed.
Useful because the original finite-dimensional coupling is directly
disintegrated given the white vector. The rare weight is not lost. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Set
open scoped ENNReal MeasureTheory ProbabilityTheory

theorem conditional_markov_price {S X:Type*} [MeasurableSpace S] [MeasurableSpace X]
    (μ ν:Measure S) [SFinite μ] [SFinite ν] (K:Kernel S X) [IsMarkovKernel K] (C:ℝ≥0∞)
    (bound:∀(g:S→ℝ≥0∞),Measurable g→(∫⁻x,g x ∂ν)≤C*(∫⁻x,g x^(2:ℝ) ∂μ)^(1/(2:ℝ)))
    (f:S×X→ℝ≥0∞) (mf:Measurable f):
    (∫⁻z,f z ∂ν ⊗ₘ K)≤C*(∫⁻z,f z^(2:ℝ) ∂μ ⊗ₘ K)^(1/(2:ℝ)):=by
  let g:=fun x=>∫⁻y,f (x,y) ∂K x
  have mg:Measurable g:=mf.lintegral_kernel_prod_right'
  rw [Measure.lintegral_compProd mf,Measure.lintegral_compProd (mf.pow_const (2:ℝ))]
  apply (bound g mg).trans
  apply mul_le_mul_of_nonneg_left _ (show 0≤C from zero_le)
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  apply lintegral_mono
  intro x
  have hc:(2:ℝ).HolderConjugate 2:=by rw [Real.holderConjugate_iff];norm_num
  have fm:Measurable (fun y:X=>f (x,y)):=mf.comp measurable_prodMk_left
  have H:=ENNReal.lintegral_mul_le_Lp_mul_Lq (K x) hc fm.aemeasurable
    (measurable_const (a:=(1:ℝ≥0∞))).aemeasurable
  have J:g x≤(∫⁻y,f (x,y)^(2:ℝ) ∂K x)^(1/(2:ℝ)):=by
    simpa only [g,Pi.mul_apply,mul_one,ENNReal.one_rpow,lintegral_const,measure_univ] using H
  have U:=ENNReal.rpow_le_rpow J (by norm_num:0≤(2:ℝ))
  rw [←ENNReal.rpow_mul,show (1/(2:ℝ))*2=1 by norm_num,ENNReal.rpow_one] at U
  exact U

theorem conditional_coupled_block_price {Ω S X:Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace X]
    (P A:Measure Ω) [SFinite P] [SFinite A] (g:Ω→S)(mg:Measurable g)
    (K:Kernel S X)[IsMarkovKernel K](C:ℝ≥0∞)
    (bound:∀(b:S→ℝ≥0∞),Measurable b→(∫⁻x,b x ∂A.map g)≤C*(∫⁻x,b x^(2:ℝ) ∂P.map g)^(1/(2:ℝ)))
    (f:S×X→ℝ≥0∞)(mf:Measurable f):
    (∫⁻z,f (g z.1,z.2) ∂A ⊗ₘ (K.comap g mg))≤
      C*(∫⁻z,f (g z.1,z.2)^(2:ℝ) ∂P ⊗ₘ (K.comap g mg))^(1/(2:ℝ)):=by
  let p:=fun z:Ω×X=>(g z.1,z.2)
  have mp:Measurable p:=(mg.comp measurable_fst).prodMk measurable_snd
  have H:=conditional_markov_price (P.map g) (A.map g) K C bound f mf
  rw [←push_pulled_kernel P K g mg,←push_pulled_kernel A K g mg,
    lintegral_map (mf.pow_const (2:ℝ)) mp,lintegral_map mf mp] at H
  exact H
#print axioms conditional_coupled_block_price
end KiwiLean.R007.BlockFourier
