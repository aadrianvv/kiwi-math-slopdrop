import KiwiLean.R404.Dec24ShapeContinuumNaturalTail
import KiwiLean.R404.Dec24ShapeNaturalObservables
/-! Genuine continuum profiles in the original raw bias z. On any
convergent sequence choose one envelope for the entire compact tail.
This controls the unbounded gyration moments while the weak topology
alone would not. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
attribute [local instance] shapeWeakMeasurable shapeWeakBorel
theorem natural_profile_continuity
    (llt:ScalarLLT)(tails:∀Λ:ℝ,0<Λ→CompactRadiusTail Λ 1 1)
    (Q:ℝ→ProbabilityMeasure ShapeSpace)(cont:Continuous Q)
    (common:∀z:ℝ,∀s:ShapeExactSequence z 1,Tendsto s.law atTop (𝓝 (Q z))):
    (∀q:ℝ,0<q→Continuous (fun z=>∫μ,(shapeGyration μ)^q ∂(Q z:Measure ShapeSpace))) ∧
    Continuous (fun z=>physicalCenteredProfile (Q z)):=by
  have step {u:ℕ→ℝ}{z:ℝ}(hu:Tendsto u atTop (𝓝 z)):
      (∀q:ℝ,0<q→Tendsto (fun i=>∫μ,(shapeGyration μ)^q ∂(Q (u i):Measure ShapeSpace)) atTop
        (𝓝 (∫μ,(shapeGyration μ)^q ∂(Q z:Measure ShapeSpace)))) ∧
      Tendsto (fun i=>physicalCenteredProfile (Q (u i))) atTop (𝓝 (physicalCenteredProfile (Q z))):=by
    obtain ⟨A,hA,h⟩:=common_limit_uniform_exponential (tails (|z|+1) (by positivity)) llt Q common
    obtain ⟨N,hn⟩:=eventually_atTop.mp ((hu.abs.eventually_lt_const (lt_add_one _)).mono fun _ b=>b.le)
    let P (i:ℕ):=Q (u (i+N))
    have W:Tendsto P atTop (𝓝 (Q z)) :=(tendsto_add_atTop_iff_nat N).mpr ((cont.tendsto z).comp hu)
    have T (i k:ℕ):(P i:Measure ShapeSpace) (shapeGood k)ᶜ≤ENNReal.ofReal (A*Real.exp (-(shapeRate/4)*(k:ℝ))):=
      h _ (hn _ (by omega)) _
    have gp:0<shapeRate/4:=by have:=shapeRate_pos;linarith
    obtain ⟨_,M⟩:=shapeGyration_weak_and_moments W hA gp T
    have C:=((ProbabilityMeasure.continuous_map continuous_shapePhysicalChart).tendsto _).comp
      (expected_centered_of_uniform_tail W gp T)
    exact ⟨fun q hq=>(tendsto_add_atTop_iff_nat N).mp (M q hq),(tendsto_add_atTop_iff_nat N).mp C⟩
  constructor
  · intro q hq
    apply continuous_iff_seqContinuous.mpr
    intro u z h
    exact (step h).1 q hq
  · apply continuous_iff_seqContinuous.mpr
    intro u z h
    exact (step h).2
theorem mean_and_rms_continuous
    (Q:ℝ→ProbabilityMeasure ShapeSpace)
    (H:∀q:ℝ,0<q→Continuous (fun z=>∫μ,(shapeGyration μ)^q ∂(Q z:Measure ShapeSpace))):
    Continuous (fun z=>∫μ,shapeGyration μ ∂(Q z:Measure ShapeSpace)) ∧
    Continuous (fun z=>Real.sqrt (∫μ,(shapeGyration μ)^2 ∂(Q z:Measure ShapeSpace))):=by
  constructor
  · simpa only [Real.rpow_one] using H 1 zero_lt_one
  · apply Real.continuous_sqrt.comp
    simpa only [Real.rpow_natCast] using H ((2:ℕ):ℝ) (by norm_num)
#print axioms natural_profile_continuity
#print axioms mean_and_rms_continuous
end KiwiLean.R404.Triangular.Shape
