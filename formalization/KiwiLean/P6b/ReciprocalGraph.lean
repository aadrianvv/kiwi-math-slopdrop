import KiwiLean.P6b.ReciprocalScale
import KiwiLean.P6b.DeletionGraph

/-! P6b reciprocal boundary: evaluated normalizer ratios for the actual
induced graph after one or two deletions. -/
namespace KiwiLean.P6b.Reciprocal
open KiwiLean.P6a KiwiLean.P6b.Deletion Filter
open scoped Topology
noncomputable section

def graphModel (t : ℕ) (H : ℝ → ℝ) {W : Type} [Fintype W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :=
  modelB t H (Fintype.card W) (density G)

theorem graphModel_pos (t : ℕ) (H : ℝ → ℝ) {W : Type} [Fintype W] [Nonempty W]
    (G : SimpleGraph W) [DecidableRel G.Adj] : 0 < graphModel t H G :=
  modelB_pos t H Fintype.card_pos _

variable {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    (u : ∀ i, V i) [∀ i, DecidableRel (dropVertex (G i) (u i)).Adj]
    {H : ℝ → ℝ} {t : ℕ} {z z' : ℝ}

theorem graph_ratio_one (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hn : Tendsto (fun i ↦ (Fintype.card (V i):ℝ)) atTop atTop)
    (hx : Tendsto (fun i ↦ density (G i)) atTop (𝓝 (pivot t)))
    (hu : Tendsto (fun i ↦ (closedNondegree (G i) (u i):ℝ)/Fintype.card (V i))
      atTop (𝓝 z)) :
    Tendsto (fun i ↦ graphModel t H (G i) /
      graphModel t H (dropVertex (G i) (u i))) atTop (𝓝 (multiplier t z)) := by
  rw [← reciprocal_factor h t z]
  exact normalizer_delete (C := fun _ ↦ scale t) (α := (t:ℝ)/2)
    G u continuousAt_const (scale_pos t).ne' (tangent_strict h ht) hn hx hu

/-- Both fractions are computed before either deletion. No adjacency
hypothesis, conditioning on the first deletion, or intermediate
record estimate is needed. -/
theorem graph_ratio_two (v : ∀ i, Rest (u i))
    [∀ i, DecidableRel (dropVertex (dropVertex (G i) (u i)) (v i)).Adj]
    (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hn : Tendsto (fun i ↦ (Fintype.card (V i):ℝ)) atTop atTop)
    (hx : Tendsto (fun i ↦ density (G i)) atTop (𝓝 (pivot t)))
    (hu : Tendsto (fun i ↦ (closedNondegree (G i) (u i):ℝ)/Fintype.card (V i))
      atTop (𝓝 z))
    (hv : Tendsto (fun i ↦ (closedNondegree (G i) (v i).val:ℝ)/Fintype.card (V i))
      atTop (𝓝 z')) :
    Tendsto (fun i ↦ graphModel t H (G i) /
      graphModel t H (dropVertex (dropVertex (G i) (u i)) (v i)))
      atTop (𝓝 (multiplier t z * multiplier t z')) := by
  rw [← reciprocal_factor h t z,← reciprocal_factor h t z']
  exact normalizer_delete_two (C := fun _ ↦ scale t) (α := (t:ℝ)/2)
    G u v continuousAt_const (scale_pos t).ne' (tangent_strict h ht) hn hx hu hv

#print axioms graph_ratio_one
#print axioms graph_ratio_two
end
end KiwiLean.P6b.Reciprocal
