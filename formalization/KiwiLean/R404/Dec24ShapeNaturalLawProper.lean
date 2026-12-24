import KiwiLean.R404.Dec24ShapeGyrationStrictPositive
import KiwiLean.R404.Dec24ShapeGyrationMomentEndpoint
import KiwiLean.R404.Dec24ShapeContinuumNaturalTail
/-! The limiting mass-one law is a.s. compactly supported, and its
literal gyration moments are finite, so its Lean real integrals cannot
be the convention for an undefined integral. Nonatomicity then gives
strict positivity. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
attribute [local instance] shapeWeakMeasurable shapeWeakBorel
theorem finite_radius_and_integrable_moments (Q:ProbabilityMeasure (FiniteMeasure (ℝ×ℝ)))
    {A γ:ℝ}(hA:1≤A)(gp:0<γ)
    (tail:∀k:ℕ,(Q:Measure (FiniteMeasure (ℝ×ℝ))) (shapeGood k)ᶜ≤ENNReal.ofReal (A*Real.exp (-γ*(k:ℝ)))):
    (∀ᵐ μ ∂(Q:Measure (FiniteMeasure (ℝ×ℝ))),∃k,μ∈shapeGood k) ∧
    ∀q:ℝ,0<q→Integrable (fun μ=>(shapeGyration μ)^q) (Q:Measure (FiniteMeasure (ℝ×ℝ))):=by
  constructor
  · apply ae_iff.mpr
    apply le_antisymm _ bot_le
    have H:Tendsto (fun k:ℕ=>A*Real.exp (-γ*(k:ℝ))) atTop (𝓝 0):=by
      simpa only [Function.comp_apply,mul_zero] using (Real.tendsto_exp_atBot.comp
        ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop_of_neg (neg_lt_zero.mpr gp))).const_mul A
    have W:Tendsto (fun k:ℕ=>ENNReal.ofReal (A*Real.exp (-γ*(k:ℝ)))) atTop (𝓝 0):=by
      simpa only [Function.comp_def,ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp H
    apply ge_of_tendsto' W
    intro k
    refine (measure_mono (μ:=(Q:Measure (FiniteMeasure (ℝ×ℝ)))) (s:={μ | ¬ ∃j, μ∈shapeGood j}) (t:=(shapeGood k)ᶜ) ?_).trans (tail k)
    intro μ hμ hk
    exact hμ ⟨k,hk⟩
  · intro q qp
    obtain ⟨_,_,I⟩:=KiwiLean.R404.Shape.dominated_positive_moment
      (E:=FiniteMeasure (ℝ×ℝ)) (a:=(3:ℝ)) qp (by norm_num) gp
    have tn (k:ℕ):(Q:Measure (FiniteMeasure (ℝ×ℝ))) {μ| (k:ℝ)≤scaledShapeGyration μ}≤
        ENNReal.ofReal (A*Real.exp (-γ*(k:ℝ))):=by
      have h:=scaledGyration_tail hA tail k
      rwa [ProbabilityMeasure.map_apply' Q measurable_scaledShapeGyration.aemeasurable (show MeasurableSet {x:ℝ|(k:ℝ)≤x} from measurableSet_Ici)] at h
    apply (I (Q:Measure (FiniteMeasure (ℝ×ℝ))) measurable_scaledShapeGyration measurable_shapeGyration _ A
      (zero_le_one.trans hA) tn).1
    exact Eventually.of_forall fun μ=>⟨div_nonneg (shapeGyration_nonneg μ) (by norm_num),shapeGyration_nonneg μ,
      by unfold scaledShapeGyration;linarith⟩
theorem natural_mean_rms_finite_positive (Q:ℝ→ProbabilityMeasure (FiniteMeasure (ℝ×ℝ)))
    (llt:ScalarLLT)(tails:∀Λ:ℝ,0<Λ→CompactRadiusTail Λ 1 1)
    (common:∀z:ℝ,∀s:ShapeExactSequence z 1,Tendsto s.law atTop (𝓝 (Q z)))
    (atoms:∀z:ℝ,∀ᵐ (μ:FiniteMeasure (ℝ×ℝ)) ∂(Q z:Measure (FiniteMeasure (ℝ×ℝ))),∀x:ℝ×ℝ,(μ:Measure (ℝ×ℝ)) {x}=0)
    (z:ℝ):
    (∀q:ℝ,0<q→Integrable (fun μ=>(shapeGyration μ)^q) (Q z:Measure (FiniteMeasure (ℝ×ℝ)))) ∧
    0<(∫μ,shapeGyration μ ∂(Q z:Measure (FiniteMeasure (ℝ×ℝ)))) ∧
    0<Real.sqrt (∫μ,(shapeGyration μ)^2 ∂(Q z:Measure (FiniteMeasure (ℝ×ℝ)))):=by
  obtain ⟨A,hA,h⟩:=common_limit_uniform_exponential (tails (|z|+1) (by positivity)) llt Q common
  obtain ⟨compact,I⟩:=finite_radius_and_integrable_moments (Q z) hA
    (show 0<shapeRate/4 by have:=shapeRate_pos;linarith) (h z (le_of_lt (lt_add_one _)))
  have i1:Integrable shapeGyration (Q z:Measure (FiniteMeasure (ℝ×ℝ))):=by simpa only [Real.rpow_one] using I 1 zero_lt_one
  have i2:Integrable (fun μ=>(shapeGyration μ)^2) (Q z:Measure (FiniteMeasure (ℝ×ℝ))):=by
    simpa only [Real.rpow_natCast] using I ((2:ℕ):ℝ) (by norm_num)
  exact ⟨I,shapeGyration_mean_rms_positive (Q z) (compact.and (atoms z)) i1 i2⟩
#print axioms finite_radius_and_integrable_moments
#print axioms natural_mean_rms_finite_positive
end KiwiLean.R404.Triangular.Shape
