import KiwiLean.P5d.GaussianEndpointTail
import KiwiLean.P5d.MeshCompact
import KiwiLean.P5d.DyadicLaw

/-! Existence and uniqueness of the comparison law on continuous paths.
A factorial subsequence is used solely to construct this law. The
invariance principle then holds along the entire dyadic sequence. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {X : Ω → ℕ → VectorD d}

theorem pathLaw_zero (P : ProbabilityMeasure Ω) (hX : Measurable X) (n : ℕ) :
    ∀ᵐ f ∂(pathLaw P X n : Measure (WalkPath d)), f 0 = 0 := by
  have hs : MeasurableSet {f : WalkPath d | f 0 = 0} :=
    (isClosed_eq (continuous_eval_const _) continuous_const).measurableSet
  apply (ae_map_iff ((polygonal_measurable n).comp hX).aemeasurable hs).mpr
  exact Eventually.of_forall (fun ω ↦ by
    change polygonal n (X ω) 0 = 0
    rw [node_value (X ω) (Nat.zero_le n) (by simp)]
    simp [walk])

theorem WalkIID.exists_brownian (h : WalkIID X (P : Measure Ω)) :
    ∃ B : ProbabilityMeasure (WalkPath d), BrownianMesh X (P : Measure Ω) B := by
  obtain ⟨G,hg⟩ := h.exists_matching
  obtain ⟨B,f,hf,hs⟩ := (h.factorial_tight hg).subsequence
    (fun n ↦ pathLaw_zero P h.measurable n.factorial)
  refine ⟨B,brownian_of_grid_laws hg (fun m ↦ ?_)⟩
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hs
    (meshSample_continuous m)
  exact tendsto_nhds_unique ht ((h.factorial_grid_limit hg m).comp hf.tendsto_atTop)

theorem WalkIID.unique_brownian (h : WalkIID X (P : Measure Ω)) :
    ∃! B : ProbabilityMeasure (WalkPath d), BrownianMesh X (P : Measure Ω) B := by
  obtain ⟨B,hB⟩ := h.exists_brownian
  exact ⟨B,hB,fun _ hC ↦
    tendsto_nhds_unique (h.dyadic_invariance hC) (h.dyadic_invariance hB)⟩

theorem WalkIID.dyadic_limit (h : WalkIID X (P : Measure Ω)) :
    ∃ B : ProbabilityMeasure (WalkPath d), BrownianMesh X (P : Measure Ω) B ∧
      Tendsto (dyadicLaw P X) atTop (𝓝 B) := by
  obtain ⟨B,hB⟩ := h.exists_brownian
  exact ⟨B,hB,h.dyadic_invariance hB⟩

#print axioms WalkIID.exists_brownian
#print axioms WalkIID.unique_brownian
#print axioms WalkIID.dyadic_limit
end
end KiwiLean.P5d
