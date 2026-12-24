import KiwiLean.R404.TriangularEuclideanDisk

/-! Exact deterministic Euclidean one-arm cutoff before any moment or coupling argument. -/
noncomputable section
open Set MeasureTheory Finset
open scoped ENNReal Classical Real BigOperators
namespace KiwiLean.R404.Triangular

def euclideanCutoffBoxScale (K : ℝ) : ℝ := max 1 (2*K)

def euclideanNoArm (R K : ℝ) : Set Config := {ω | EuclideanArm (K*R) ω}ᶜ

theorem measurableSet_euclideanNoArm (R K : ℝ) : MeasurableSet (euclideanNoArm R K) :=
  (measurableSet_euclideanArm _).compl

theorem originCluster_subset_cutoffBox {R K : ℝ} (hR : 0 ≤ R) {ω : Config}
    (hω : ω ∈ euclideanNoArm R K) :
    originCluster ω ⊆ latticeBox (euclideanCutoffBoxScale K*R) := by
  intro x hx
  have hd : euclideanRadius x < K*R :=
    lt_of_not_ge (fun hx' => hω ⟨x,hx,hx'⟩)
  have he := latticeRadius_le_twice_euclidean x
  have hf := mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) (2*K)) hR
  change (siteRadius x:ℝ) ≤ euclideanCutoffBoxScale K*R
  dsimp only [euclideanCutoffBoxScale]
  linarith only [hd,he,hf]

theorem originCluster_finite_on_euclideanNoArm {R K : ℝ} (hR : 0 ≤ R) {ω : Config}
    (hω : ω ∈ euclideanNoArm R K) : (originCluster ω).Finite :=
  (finite_latticeBox _).subset (originCluster_subset_cutoffBox hR hω)

theorem originVolume_eq_truncated_on_euclideanNoArm {R K : ℝ} (hR : 0 ≤ R) {ω : Config}
    (hω : ω ∈ euclideanNoArm R K) :
    ((originCluster ω).ncard:ℝ) = truncatedVolume (euclideanCutoffBoxScale K*R) ω := by
  rw [truncatedVolume,Set.inter_eq_left.mpr (originCluster_subset_cutoffBox hR hω)]
  rfl

end KiwiLean.R404.Triangular
end
