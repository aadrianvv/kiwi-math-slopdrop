import KiwiLean.R404.Dec24ShapeExpectedCenteredConvergence
/-! Map an outer law through a genuine possibly noncontinuous shape
observable by agreeing with continuous versions on compact supports.
The result holds for *laws* valued in another weak space, not just
coordinates or scalar expectations. No metric model of its weak
topology is imposed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
attribute [local instance] shapeWeakMeasurable shapeWeakBorel
theorem map_of_good_approximants {Y:Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {P:ℕ→ProbabilityMeasure ShapeSpace}{Q:ProbabilityMeasure ShapeSpace}
    (W:Tendsto P atTop (𝓝 Q)) {A γ:ℝ}(gp:0<γ)
    (tail:∀i k:ℕ,(P i:Measure ShapeSpace) (shapeGood k)ᶜ≤ENNReal.ofReal (A*Real.exp (-γ*(k:ℝ))))
    {f:ShapeSpace→Y}(mf:Measurable f)(g:ℕ→ShapeSpace→Y)(cg:∀k,Continuous (g k))
    (same:∀k:ℕ,∀μ∈shapeGood k,f μ=g k μ):
    Tendsto (fun i=>(P i).map f) atTop (𝓝 (Q.map f)):=by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro φ
  let F (μ:ShapeSpace):ℝ:=φ (f μ)
  have mF:Measurable F:=φ.continuous.measurable.comp mf
  have v:Tendsto (fun i=>(P i).map F) atTop (𝓝 (Q.map F)):=by
    apply KiwiLean.R404.Shape.weak_map_of_continuous_approximants W mF (fun k μ=>φ (g k μ))
      (fun k=>φ.continuous.comp (cg k))
    intro e ep
    have H:Tendsto (fun k:ℕ=>A*Real.exp (-γ*(k:ℝ))) atTop (𝓝 0):=by
      simpa only [Function.comp_apply,mul_zero] using (Real.tendsto_exp_atBot.comp
        ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop_of_neg (neg_lt_zero.mpr gp))).const_mul A
    obtain ⟨k,hk⟩:=(H.eventually_lt_const ep).exists
    have b:ENNReal.ofReal (A*Real.exp (-γ*(k:ℝ)))≤ENNReal.ofReal e:=ENNReal.ofReal_le_ofReal hk.le
    have bound (νk:ProbabilityMeasure ShapeSpace)
        (small:(νk:Measure ShapeSpace) (shapeGood k)ᶜ≤ENNReal.ofReal (A*Real.exp (-γ*(k:ℝ)))):
        (νk:Measure ShapeSpace).real {μ|F μ≠φ (g k μ)}≤e:=by
      have sub:{μ:ShapeSpace|F μ≠φ (g k μ)}⊆(shapeGood k)ᶜ:=by
        intro μ bad hμ
        exact bad (congrArg φ (same k μ hμ))
      exact (measureReal_mono sub).trans (by simpa only [measureReal_def,ENNReal.toReal_ofReal ep.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (small.trans b))
    exact ⟨k,fun i=>bound (P i) (tail i k),bound Q (shapeGood_tail_limit W k fun i=>tail i k)⟩
  let ψ:=clipScalar ‖φ‖ (norm_nonneg _)
  have fix (μ:ShapeSpace):ψ (F μ)=F μ:=by
    have h:|F μ|≤‖φ‖:=φ.norm_coe_le_norm _
    change max _ (min _ _)=_
    exact (by rw [min_eq_left (abs_le.mp h).2,max_eq_right (abs_le.mp h).1])
  have eval (ν:ProbabilityMeasure ShapeSpace):
      (∫y,ψ y ∂(ν.map F:Measure ℝ))=(∫y,φ y ∂(ν.map f:Measure Y)):=by
    simp only [ProbabilityMeasure.toMeasure_map,integral_map mF.aemeasurable ψ.continuous.measurable.aestronglyMeasurable,
      integral_map mf.aemeasurable φ.continuous.measurable.aestronglyMeasurable]
    apply integral_congr_ae;exact Eventually.of_forall fix
  simpa only [eval] using (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp v) ψ
#print axioms map_of_good_approximants
end KiwiLean.R404.Triangular.Shape
