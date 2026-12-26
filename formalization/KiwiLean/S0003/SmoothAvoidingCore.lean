import KiwiLean.S0003.SmoothCoreMajorant

/-! The genuine smooth killed core vanishes on an open neighborhood of
its obstacle, not merely almost everywhere on the obstacle. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set MeasureTheory Manifold
open scoped ENNReal NNReal Manifold ContDiff Topology
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace H] (I:ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [MeasurableSpace M] [RiemannianBundle (fun (x:M)=>TangentSpace I x)]

def smoothAvoidingEpigraph (ν:Measure M) [IsFiniteMeasure ν] (A:Set M):Set (Lp ℝ 2 ν × ℝ):=
  {z|∃ (f h:M→ℝ) (hf:MemLp f 2 ν),ContMDiff I 𝓘(ℝ,ℝ) 1 f ∧ Integrable h ν ∧
   (∀p,‖mvfderiv I f p‖^2≤h p) ∧ z.1=hf.toLp f ∧ (1/2:ℝ)*(∫p,h p ∂ν)≤z.2 ∧
   ∃U:Set M,IsOpen U ∧ A⊆U ∧ EqOn f 0 U}

end KiwiLean.S0003
