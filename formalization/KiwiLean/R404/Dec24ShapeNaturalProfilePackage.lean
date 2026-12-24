import KiwiLean.R404.Dec24ShapeNaturalProfileContinuity
import KiwiLean.R404.Dec24ShapeNaturalLawProper
import KiwiLean.R404.Dec24ShapeLiteralCenteredEmpirical
/-! All natural-scale §5 outputs of K1613, taken from one underlying
joint (tilt, mass) law. Mean, RMS, arbitrary real moments and the
per-cluster centered physical profile vary continuously in the raw
variable, not an independently chosen time parametrization. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
attribute [local instance] shapeWeakMeasurable shapeWeakBorel
structure NaturalProfileConclusions (Q:ℝ→ProbabilityMeasure ShapeSpace):Prop where
  sequential:∀(z:ℝ)(n:ℕ→ℕ)(p:ℕ→Set.Icc (0:ℝ) 1), (∀i,0<n i) →
    ∀pos:∀i,0<fullVolumeMass (p i) (n i), Tendsto n atTop atTop →
    Tendsto (fun i=>((p i:ℝ)-1/2)*(n i:ℝ)^(36/91:ℝ)) atTop (𝓝 z) →
    let P:=fun i=>exactShapeWeakLaw (p i) (n i) (shapeNaturalScale (n i)) (pos i)
    Tendsto (fun i=>(P i).map shapeGyration) atTop (𝓝 ((Q z).map shapeGyration)) ∧
    (∀q:ℝ,0<q→Tendsto (fun i=>∫μ,(shapeGyration μ)^q ∂(P i:Measure ShapeSpace)) atTop
      (𝓝 (∫μ,(shapeGyration μ)^q ∂(Q z:Measure ShapeSpace)))) ∧
    Tendsto (fun i=>physicalCenteredProfile (P i)) atTop (𝓝 (physicalCenteredProfile (Q z)))
  momentContinuous:∀q:ℝ,0<q→Continuous (fun z=>∫μ,(shapeGyration μ)^q ∂(Q z:Measure ShapeSpace))
  centeredContinuous:Continuous (fun z=>physicalCenteredProfile (Q z))
  meanContinuous:Continuous (fun z=>∫μ,shapeGyration μ ∂(Q z:Measure ShapeSpace))
  rmsContinuous:Continuous (fun z=>Real.sqrt (∫μ,(shapeGyration μ)^2 ∂(Q z:Measure ShapeSpace)))
  proper:∀z:ℝ,(∀q:ℝ,0<q→Integrable (fun μ=>(shapeGyration μ)^q) (Q z:Measure ShapeSpace)) ∧
    0<(∫μ,shapeGyration μ ∂(Q z:Measure ShapeSpace)) ∧
    0<Real.sqrt (∫μ,(shapeGyration μ)^2 ∂(Q z:Measure ShapeSpace))
theorem natural_profile_from_shape_family
    (llt:ScalarLLT)(tails:∀Λ:ℝ,0<Λ→CompactRadiusTail Λ 1 1)
    (Q:(ℝ×Set.Ioi (0:ℝ))→ProbabilityMeasure ShapeSpace)(cont:Continuous Q)
    (common:∀t,∀s:ShapeExactSequence t.1 t.2.val,Tendsto s.law atTop (𝓝 (Q t)))
    (atoms:∀t,∀ᵐ (μ:ShapeSpace) ∂(Q t:Measure ShapeSpace),∀x:ℝ×ℝ,(μ:Measure (ℝ×ℝ)) {x}=0):
    NaturalProfileConclusions (fun z=>Q (z,(⟨(1:ℝ),by change (0:ℝ)<1; norm_num⟩ : Set.Ioi (0:ℝ)))):=by
  let S (z:ℝ):=Q (z,(⟨(1:ℝ),by change (0:ℝ)<1; norm_num⟩ : Set.Ioi (0:ℝ)))
  have hc:Continuous S:=cont.comp (continuous_id.prodMk continuous_const)
  have conv (z:ℝ)(s:ShapeExactSequence z 1):Tendsto s.law atTop (𝓝 (S z)):=common (z,(⟨1,by norm_num⟩ : Set.Ioi (0:ℝ))) s
  obtain ⟨MC,CC⟩:=natural_profile_continuity llt tails S hc conv
  obtain ⟨Mean,RMS⟩:=mean_and_rms_continuous S MC
  refine ⟨?_,MC,CC,Mean,RMS,?_⟩
  · intro z n p hn pos hl hb
    exact actual_natural_observables_of_common (tails (|z|+1) (by positivity)) n p hn pos hl hb (conv z)
  · exact natural_mean_rms_finite_positive S llt tails conv (fun z=>atoms (z,(⟨(1:ℝ),by change (0:ℝ)<1; norm_num⟩ : Set.Ioi (0:ℝ))))
#print axioms natural_profile_from_shape_family
end KiwiLean.R404.Triangular.Shape
