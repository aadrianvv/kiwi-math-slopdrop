import KiwiLean.P5d.BrownianMesh
import KiwiLean.P5d.DyadicTransfer

/-! Dyadic invariance and the fixed-scale upper transfer. The comparison
law is an actual probability measure on continuous paths, specified by
its increments. No path or finite-dimensional convergence is postulated. -/
namespace KiwiLean.P5d
open Filter MeasureTheory
open scoped Topology
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {d : ℕ} {P : ProbabilityMeasure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}

theorem WalkIID.dyadic_mesh_clt (h : WalkIID X (P : Measure Ω))
    (hB : BrownianMesh X (P : Measure Ω) B) : DyadicMeshCLT P X B := by
  intro k
  have ht : Tendsto (fun j : ℕ ↦ (2:ℕ)^(j-k)) atTop atTop := by
    refine tendsto_atTop.mpr (fun M ↦ ?_)
    filter_upwards [eventually_ge_atTop (M+k)] with j hj
    exact (show M ≤ j-k by omega).trans (show j-k < 2^(j-k) from Nat.lt_two_pow_self).le
  apply ((h.fixed_mesh_clt hB (2^k-1)).comp ht).congr'
  filter_upwards [eventually_ge_atTop k] with j hj
  have hk : 1 ≤ (2:ℕ)^k := show 0 < (2:ℕ)^k by positivity
  change meshLaw (2^k-1) (pathLaw P X ((2^k-1+1)*2^(j-k))) =
    meshLaw (2^k-1) (pathLaw P X (2^j))
  rw [Nat.sub_add_cancel hk,← pow_add,Nat.add_sub_of_le hj]

theorem WalkIID.dyadic_invariance (h : WalkIID X (P : Measure Ω))
    (hB : BrownianMesh X (P : Measure Ω) B) :
    Tendsto (dyadicLaw P X) atTop (𝓝 B) :=
  h.dyadic_weak (h.dyadic_mesh_clt hB)

theorem WalkIID.fixed_scale_upper (h : WalkIID X (P : Measure Ω))
    (hB : BrownianMesh X (P : Measure Ω) B) (k : ℕ) :
    limsup (fun j : ℕ ↦ ∫ ω, (dyadic k (polygonal (2^j) (X ω)):ℝ)^2 ∂(P : Measure Ω))
      atTop ≤ cellSecond (2^k) B :=
  h.dyadic_second_upper (h.dyadic_mesh_clt hB) (2^k)

#print axioms WalkIID.dyadic_invariance
#print axioms WalkIID.fixed_scale_upper
end
end KiwiLean.P5d
