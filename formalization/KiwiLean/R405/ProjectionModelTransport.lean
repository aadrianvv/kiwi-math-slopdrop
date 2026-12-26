import KiwiLean.R405.PrescribedCoverBiholomorph
/-! # Genuine analytic covering charts are preserved in uniformizing coordinates
The map below is the original path-cover projection precomposed with an actual
biholomorphism, not an arbitrary covering assumed holomorphic. This is the
bridge from the three universal models to the physical disk-Montel argument.
-/
namespace KiwiLean.R405
open Set Filter Function Topology
open scoped Manifold ContDiff
noncomputable section

theorem projection_reads_in_model {E X Z:Type*} [TopologicalSpace E] [ChartedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
    [IsManifold 𝓘(ℂ) ω Z] (p:E→X) (hr:ProjectionChartReads p)
    (q:Z ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ E) : ProjectionChartReads (p ∘ q) := by
  intro u
  obtain ⟨e,he,h,hh,eu,hu,mp,eq⟩:=hr (q u)
  let a:=q.toHomeomorph.transOpenPartialHomeomorph e
  have ha:a∈IsManifold.maximalAtlas 𝓘(ℂ) ω Z := by
    apply a.mem_maximalAtlas_of_contMDiffOn
    · exact (contMDiffOn_of_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) he).comp
        q.contMDiff.contMDiffOn (fun _ hx=>hx)
    · exact q.symm.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
        (I:=𝓘(ℂ)) (n:=ω) he)
  exact ⟨a,ha,h,hh,eu,hu,(fun _ hx=>mp hx),fun w hw=>eq (q w) hw⟩

/-- A normalized universal model retains the original projection and all its
genuine local analytic inverses, and has exactly the same downstairs range. -/
theorem analytic_cover_in_model {E X Z:Type*} [TopologicalSpace E] [ChartedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
    [IsManifold 𝓘(ℂ) ω Z] (p:E→X) (hp:IsCoveringMap p) (onto:Surjective p)
    (hr:ProjectionChartReads p) (q:Z ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ E) :
    IsCoveringMap (p ∘ q) ∧ Surjective (p ∘ q) ∧ ProjectionChartReads (p ∘ q) :=
  ⟨hp.comp_homeomorph q.toHomeomorph,onto.comp q.surjective,projection_reads_in_model p hr q⟩

#print axioms analytic_cover_in_model
end
end KiwiLean.R405
