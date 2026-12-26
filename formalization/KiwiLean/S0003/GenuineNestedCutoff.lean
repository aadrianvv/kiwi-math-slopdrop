import KiwiLean.S0003.GenuineCompactSmoothSlope
import Mathlib.Geometry.Manifold.PartitionOfUnity
/-! An actual bounded-slope smooth cutoff separating a closed physical
obstacle from the exterior of an open enlargement. Both plateaus hold on
neighborhoods, not just pointwise on the sets. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Filter Metric MeasureTheory Manifold
open scoped ENNReal NNReal Manifold ContDiff Topology
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] (I:ModelWithCorners ℝ E H)
    [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun (x:M)=>TangentSpace I x)] [IsManifold I ∞ M] [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun (x:M)=>TangentSpace I x)] [CompactSpace M]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold I M] in
theorem genuine_nested_cutoff (A U:Set M) (closed:IsClosed A) (op:IsOpen U) (sub:A⊆U):
    ∃ (χ:M→ℝ) (N:Set M) (B:ℝ),ContMDiff I 𝓘(ℝ,ℝ) 1 χ ∧ IsOpen N ∧ A⊆N ∧
      (∀x∈N,χ x=0) ∧ (∀x∉U,χ=ᶠ[𝓝 x] fun _=>1) ∧ (∀x,χ x∈Icc 0 1) ∧
      0≤B ∧ ∀x,‖mvfderiv I χ x‖^2≤B := by
  have ds:Disjoint A Uᶜ:=Set.disjoint_left.mpr (fun x hx no=>no (sub hx))
  obtain ⟨χ,z,o,bounds⟩:=exists_contMDiffMap_zero_one_nhds_of_isClosed I closed op.isClosed_compl ds (n:=1)
  obtain ⟨N,no,an,nz⟩:=mem_nhdsSet_iff_exists.mp z
  have eq (x:M) (hx:x∉U): (χ:M→ℝ)=ᶠ[𝓝 x] fun _=>1:=
    mem_nhdsSet_iff_forall.mp o x hx
  obtain ⟨B,bn,lim⟩:=true_global_smooth_slope I (χ:M→ℝ) χ.contMDiff
  exact ⟨χ,N,B,χ.contMDiff,no,an,fun x hx=>nz hx,eq,bounds,bn,lim⟩

#print axioms genuine_nested_cutoff
end KiwiLean.S0003
