import KiwiLean.P5e.RestartWindow
import KiwiLean.P5e.PlanarRotation

/-! Pull back deterministic Gaussian meshes along a normalized window
of the infinite path law. -/
namespace KiwiLean.P5e.Wedge
open MeasureTheory ProbabilityTheory KiwiLean.P5d Pieces Restart
open scoped NNReal
noncomputable section

def observe (t : ℝ≥0) : Path → ℝ → Plane := project axes ∘ normWindow t

theorem observe_cont (t : ℝ≥0) (x : Path) : Continuous (observe t x) :=
  axes.continuous.comp ((normWindow t x).continuous.comp continuous_projIcc)

theorem pullback {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → Trajectory} {N : ℕ} {h : ℝ}
    (G : GaussianMesh h N X μ) {f : Ω' → Ω} (hf : Measurable f) (he : ν.map f = μ) :
    GaussianMesh h N (X ∘ f) ν := by
  refine ⟨G.meas.comp hf,?_,?_⟩
  · intro i hi
    rw [← Function.comp_assoc,← Measure.map_map ((delta_meas i).comp G.meas) hf,he,
      G.increments i hi]
  intro i hi
  have hm : Measurable (past i) := by
    refine Measurable.of_eval fun j ↦ ?_
    unfold past
    by_cases hj : j ≤ i
    · simp only [ite_eq_left hj]; exact measurable_pi_apply _
    · simp only [ite_eq_right hj]; exact measurable_const
  have hu := hm.comp G.meas
  have hv := (delta_meas i).comp G.meas
  refine (indepFun_iff_map_prod_eq_prod_map_map (hu.comp hf).aemeasurable
    (hv.comp hf).aemeasurable).mpr ?_
  have hi' := (G.fresh i hi).map_prod_eq_prod_map_map hu.aemeasurable hv.aemeasurable
  rw [← he,Measure.map_map (hu.prodMk hv) hf,Measure.map_map hu hf,Measure.map_map hv hf] at hi'
  exact hi'

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ → VectorD 2} {B : ProbabilityMeasure Piece}

theorem observe_mesh (H : BrownianMesh X μ B)
    (h : (B : Measure Piece).map (endpoint axes) = planar 1)
    {t : ℝ≥0} (ht : 0 < t) (N : ℕ) (hn : 0 < N) :
    GaussianMesh (N:ℝ)⁻¹ N (sample N ∘ observe t) (Law B) :=
  pullback ((projected_law axes H h).mesh N hn) (normWindow_meas t)
    (normWindow_law H ht).map_eq

#print axioms observe_mesh
end
end KiwiLean.P5e.Wedge