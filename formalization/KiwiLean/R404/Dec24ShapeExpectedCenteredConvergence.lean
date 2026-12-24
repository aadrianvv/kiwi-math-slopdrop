import KiwiLean.R404.Dec24ShapeCenterAgreement
import KiwiLean.R404.Dec24ShapeWeakLawSupport
/-! Weak convergence of the *averaged probability measures* obtained
by centering at each cluster's barycenter. This is not a pointwise
density statement. Bounded Lipschitz tests determine the weak topology. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
attribute [local instance] shapeWeakMeasurable shapeWeakBorel
theorem expected_centered_of_uniform_tail {P:ℕ→ProbabilityMeasure ShapeSpace}{Q:ProbabilityMeasure ShapeSpace}
    (weak:Tendsto P atTop (𝓝 Q)){C γ:ℝ}(gp:0<γ)
    (tail:∀i k:ℕ,(P i:Measure ShapeSpace) (shapeGood k)ᶜ≤ENNReal.ofReal (C*Real.exp (-γ*(k:ℝ)))):
    Tendsto (fun i=>expectedCenteredProfile (P i)) atTop (𝓝 (expectedCenteredProfile Q)):=by
  have limit (k:ℕ):=(shapeGood_tail_limit weak k (fun i=>tail i k))
  have small (e:ℝ)(ep:0<e):∃k:ℕ,(∀i,(P i:Measure ShapeSpace).real (shapeGood k)ᶜ≤e) ∧ (Q:Measure ShapeSpace).real (shapeGood k)ᶜ≤e:=by
    have H:Tendsto (fun k:ℕ=>C*Real.exp (-γ*(k:ℝ))) atTop (𝓝 0):=by
      simpa only [Function.comp_apply,mul_zero] using (Real.tendsto_exp_atBot.comp
        ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop_of_neg (neg_lt_zero.mpr gp))).const_mul C
    obtain ⟨k,hk⟩:=(H.eventually_lt_const ep).exists
    have b:ENNReal.ofReal (C*Real.exp (-γ*(k:ℝ)))≤ENNReal.ofReal e:=ENNReal.ofReal_le_ofReal hk.le
    refine ⟨k,fun i=>?_,?_⟩
    · simpa only [measureReal_def,ENNReal.toReal_ofReal ep.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top ((tail i k).trans b)
    · simpa only [measureReal_def,ENNReal.toReal_ofReal ep.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top ((limit k).trans b)
  apply MeasureTheory.tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f fb
  rintro ⟨L,lf⟩
  let φ:BoundedContinuousFunction (ℝ×ℝ) ℝ:={toFun:=f,continuous_toFun:=lf.continuous,map_bounded':=fb}
  have lip:LipschitzWith L φ:=lf
  have W:Tendsto (fun i=>(P i).map (centeredTest φ)) atTop (𝓝 (Q.map (centeredTest φ))):=by
    apply KiwiLean.R404.Shape.weak_map_of_continuous_approximants weak (measurable_centeredTest φ) (fun k=>approximateTest k φ) (fun k=>continuous_approximateTest k lip)
    intro e ep
    obtain ⟨k,q,r⟩:=small e ep
    have sub:{μ:ShapeSpace|centeredTest φ μ≠approximateTest k φ μ}⊆(shapeGood k)ᶜ:=by
      intro μ bad good;exact bad (true_centered_eq good φ)
    exact ⟨k,fun i=>(measureReal_mono sub).trans (q i),(measureReal_mono sub).trans r⟩
  let ψ:=clipScalar ‖φ‖ (norm_nonneg _)
  have cut (μ:ShapeSpace):ψ (centeredTest φ μ)=centeredTest φ μ:=by
    have m:=abs_le.mp (show |centeredTest φ μ|≤‖φ‖ from (Real.norm_eq_abs _ ▸ centeredTest_bound φ μ))
    change max _ (min _ _)=_
    rw [min_eq_left m.2,max_eq_right m.1]
  have eval (ν:ProbabilityMeasure ShapeSpace):
      (∫ y,ψ y ∂(ν.map (centeredTest φ):Measure ℝ))=(∫ y,f y ∂(expectedCenteredProfile ν:Measure (ℝ×ℝ))):=by
    change _=∫y,φ y ∂(expectedCenteredProfile ν:Measure (ℝ×ℝ))
    rw [expectedCenteredProfile_integral,ProbabilityMeasure.toMeasure_map,
      integral_map (measurable_centeredTest φ).aemeasurable ψ.continuous.measurable.aestronglyMeasurable]
    apply integral_congr_ae;exact Eventually.of_forall cut
  have V:=(ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp W) ψ
  simpa only [eval] using V
#print axioms expected_centered_of_uniform_tail
end KiwiLean.R404.Triangular.Shape
