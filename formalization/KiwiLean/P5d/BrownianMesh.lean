import KiwiLean.P5d.MeshPrimitive

/-! A Brownian law is specified by continuous paths starting at zero
and independent, covariance-matched Gaussian increments on every
uniform grid. The convergence theorem below proves the finite-grid
CLT from these marginal laws; it does not assume a limit theorem. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {d : ℕ} {P : ProbabilityMeasure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}

structure BrownianMesh (X : Ω → ℕ → VectorD d) (μ : Measure Ω)
    (B : ProbabilityMeasure (WalkPath d)) : Prop where
  start : ∀ᵐ f ∂(B : Measure (WalkPath d)), f 0 = 0
  independent : ∀ m : ℕ, iIndepFun (normalizedIncrement (d := d) m) (B : Measure (WalkPath d))
  gaussian : ∀ (m : ℕ) (b : Fin (m+1)),
    MatchingGaussian X μ (normalizedIncrement m b) (B : Measure (WalkPath d))

theorem meshLaw_pathLaw (P : ProbabilityMeasure Ω) {X : Ω → ℕ → VectorD d}
    (hX : Measurable X) (m n : ℕ) :
    meshLaw m (pathLaw P X n) = P.map (meshSample m ∘ polygonal n ∘ X) := by
  apply Subtype.ext
  exact Measure.map_map (meshSample_continuous m).measurable ((polygonal_measurable n).comp hX)

theorem WalkIID.fixed_mesh_clt (h : WalkIID X (P : Measure Ω))
    (hB : BrownianMesh X (P : Measure Ω) B) (m : ℕ) :
    Tendsto (fun n ↦ meshLaw m (pathLaw P X ((m+1)*n))) atTop (𝓝 (meshLaw m B)) := by
  have hc := (h.block_clt (normalizedIncrement_measurable m)
    (hB.independent m) (hB.gaussian m)).continuous_comp (meshPrimitive_continuous (m+1))
  have hd : TendstoInDistribution (fun n ↦ meshSample m ∘ polygonal ((m+1)*n) ∘ X)
      atTop (meshSample m) (fun _ ↦ (P : Measure Ω)) (B : Measure (WalkPath d)) := by
    refine hc.congr (fun n ↦ Filter.Eventually.of_forall (fun ω ↦ primitive_walk m n X ω)) ?_
    filter_upwards [hB.start] with f hf
    exact primitive_path m hf
  simp_rw [meshLaw_pathLaw P h.measurable]
  exact hd.tendsto

#print axioms WalkIID.fixed_mesh_clt
end
end KiwiLean.P5d
