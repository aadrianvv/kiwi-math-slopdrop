import KiwiLean.R404.Dec24ShapeRareGoodMapping
import KiwiLean.R404.Dec24ShapeTranslateLaw
import KiwiLean.R404.Dec24ShapeNaturalExponential
/-! The proof paragraph of K1613 §5 also yields convergence in law
of the barycenter and of the *random translated empirical measure*
itself. The averaged centered physical profile is a separate, already
checked statement. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
attribute [local instance] shapeWeakMeasurable shapeWeakBorel
theorem center_eq_on_good {k:ℕ}{μ:ShapeSpace}(hg:μ∈shapeGood k):barycenter μ=clippedCenter (2*k) μ:=by
  apply Eq.symm
  apply clippedCenter_eq hg.1
  apply (FiniteMeasure.null_iff_toMeasure_null _ _).mpr
  exact ae_iff.mp (hg.2.mono fun _ hx=>axial_mem_of_physical hx)
def jointCenter (μ:ShapeSpace):(ℝ×ℝ)×ShapeSpace:=(barycenter μ,centeredShape μ)
def jointCenterApprox (k:ℕ)(μ:ShapeSpace):(ℝ×ℝ)×ShapeSpace:=
  (clippedCenter (2*k) μ,translated μ (clippedCenter (2*k) μ))
theorem measurable_jointCenter:Measurable jointCenter:=measurable_barycenter.prodMk measurable_centeredShape
set_option maxHeartbeats 600000 in
theorem continuous_jointCenterApprox (k:ℕ):Continuous (jointCenterApprox k):=by
  change Continuous (fun μ:ShapeSpace=>(clippedCenter (2*k) μ,translated μ (clippedCenter (2*k) μ)))
  have pair:Continuous (fun μ:ShapeSpace=>(μ,clippedCenter (2*k) μ)) := continuous_id.prodMk (continuous_clippedCenter (2*k))
  have t:Continuous ((fun q:ShapeSpace×(ℝ×ℝ)=>translated q.1 q.2) ∘ (fun μ:ShapeSpace=>(μ,clippedCenter (2*k) μ))) := continuous_translated.comp pair
  exact (continuous_clippedCenter (2*k)).prodMk t
set_option maxHeartbeats 600000 in
theorem joint_centered_law {P:ℕ→ProbabilityMeasure ShapeSpace}{Q:ProbabilityMeasure ShapeSpace}
    (W:Tendsto P atTop (𝓝 Q)) {A γ:ℝ}(gp:0<γ)
    (tail:∀i k:ℕ,(P i:Measure ShapeSpace) (shapeGood k)ᶜ≤ENNReal.ofReal (A*Real.exp (-γ*(k:ℝ)))):
    Tendsto (fun i=>(P i).map jointCenter) atTop (𝓝 (Q.map jointCenter)):=by
  let : SecondCountableTopologyEither (ℝ×ℝ) ShapeSpace := ⟨Or.inl inferInstance⟩
  refine map_of_good_approximants (Y:=(ℝ×ℝ)×ShapeSpace) (f:=jointCenter) W gp tail measurable_jointCenter jointCenterApprox continuous_jointCenterApprox ?_
  intro k μ hm
  change (barycenter μ,translated μ (barycenter μ))=_
  rw [center_eq_on_good hm];rfl
theorem actual_natural_joint_centered {Λ:ℝ}(tail:CompactRadiusTail Λ 1 1)
    (n:ℕ→ℕ)(p:ℕ→Set.Icc (0:ℝ) 1)(pos:∀i,0<fullVolumeMass (p i) (n i))
    (large:Tendsto n atTop atTop)
    (bias:∀ᶠ i:ℕ in atTop, |((p i:ℝ)-1/2)*(n i:ℝ)^(36/91:ℝ)|≤Λ)
    {Q:ProbabilityMeasure ShapeSpace}
    (weak:Tendsto (fun i=>exactShapeWeakLaw (p i) (n i) (shapeNaturalScale (n i)) (pos i)) atTop (𝓝 Q)):
    Tendsto (fun i=>(exactShapeWeakLaw (p i) (n i) (shapeNaturalScale (n i)) (pos i)).map jointCenter)
      atTop (𝓝 (Q.map jointCenter)):=by
  let P i:=exactShapeWeakLaw (p i) (n i) (shapeNaturalScale (n i)) (pos i)
  obtain ⟨C,_,T⟩:=actual_natural_exponential tail
  have H:∀ᶠ i:ℕ in atTop,∀k:ℕ,(P i:Measure ShapeSpace) (shapeGood k)ᶜ≤
      ENNReal.ofReal (C*Real.exp (-(shapeRate/4)*(k:ℝ))):=by
    filter_upwards [large.eventually T,bias] with i ti bi
    exact ti (p i) bi (pos i)
  obtain ⟨N,hN⟩:=eventually_atTop.mp H
  have WS:Tendsto (fun i=>P (i+N)) atTop (𝓝 Q):=(tendsto_add_atTop_iff_nat N).mpr weak
  exact (tendsto_add_atTop_iff_nat N).mp (joint_centered_law WS (show 0<shapeRate/4 by have :=shapeRate_pos;linarith) (fun i=>hN (i+N) (by omega)))
#print axioms joint_centered_law
#print axioms actual_natural_joint_centered
end KiwiLean.R404.Triangular.Shape
