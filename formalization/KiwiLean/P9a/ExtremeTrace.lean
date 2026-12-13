import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.ByContra

/-! Convex traces on a finite ground set admit one-point extensions.
The original convex constraints need not be open or closed. -/
namespace KiwiLean.P9a
open Set
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y A B : Set E}

/-- Closure is relative to the finite ground set, not topological. -/
def HullClosed (Y A : Set E) : Prop :=
  A ⊆ Y ∧ Y ∩ convexHull ℝ A ⊆ A

theorem hullClosed_inter (Y : Set E) (hB : Convex ℝ B) : HullClosed Y (Y ∩ B) :=
  ⟨inter_subset_left, fun _ h ↦ ⟨h.1, convexHull_min inter_subset_right hB h.2⟩⟩

private theorem outside_extreme (hY : Y.Finite) (hA : HullClosed Y A)
    (hB : B ⊆ Y) (hBA : ¬ B ⊆ A) :
    ∃ x ∈ (convexHull ℝ B).extremePoints ℝ, x ∉ A := by
  by_contra! h
  have he : (convexHull ℝ B).extremePoints ℝ ⊆ A := fun x hx ↦ h x hx
  have hc : convexHull ℝ B ⊆ convexHull ℝ A := by
    have H := closure_minimal (convexHull_mono (𝕜 := ℝ) he)
      ((hY.subset hA.1).isCompact_convexHull ℝ).isClosed
    rw [closure_convexHull_extremePoints ((hY.subset hB).isCompact_convexHull ℝ)
      (convex_convexHull ℝ B)] at H
    exact H
  exact hBA fun x hx ↦ hA.2 ⟨hB hx, hc (subset_convexHull ℝ B hx)⟩

/-- A minimal larger convex trace has just one new point, and this
point is extreme even in the continuous convex hull of that trace. -/
theorem HullClosed.extend (hA : HullClosed Y A) (hY : Y.Finite) (hne : ¬ Y ⊆ A) :
    ∃ x ∈ Y, x ∉ A ∧ HullClosed Y (insert x A) ∧
      x ∈ (convexHull ℝ (insert x A)).extremePoints ℝ := by
  let U := {T : Set E | HullClosed Y T ∧ A ⊆ T ∧ ¬ T ⊆ A}
  have hf : U.Finite := hY.powerset.subset (fun _ h ↦ h.1.1)
  have hn : U.Nonempty := ⟨Y, ⟨Subset.rfl, inter_subset_left⟩, hA.1, hne⟩
  obtain ⟨T, hT, hmin⟩ := hf.exists_minimal hn
  obtain ⟨x, hx, hxa⟩ := outside_extreme hY hA hT.1.1 hT.2.2
  have hxt : x ∈ T := extremePoints_convexHull_subset hx
  have hdel : HullClosed Y (T \ {x}) := by
    have hc := ((convex_convexHull ℝ T).mem_extremePoints_iff_convex_sdiff.mp hx).2
    have hs : T \ {x} ⊆ convexHull ℝ T \ {x} :=
      fun _ h ↦ ⟨subset_convexHull ℝ T h.1, h.2⟩
    refine ⟨sdiff_subset.trans hT.1.1, ?_⟩
    intro z hz
    have hh := convexHull_min hs hc hz.2
    exact ⟨hT.1.2 ⟨hz.1, hh.1⟩, hh.2⟩
  have had : A ⊆ T \ {x} := by
    intro y hy
    refine ⟨hT.2.1 hy, ?_⟩
    change y ≠ x
    exact fun h ↦ hxa (h ▸ hy)
  have he : T \ {x} ⊆ A := by
    by_contra h
    have hh : T ⊆ T \ {x} := hmin ⟨hdel, had, h⟩ sdiff_subset
    exact (hh hxt).2 rfl
  have ht : insert x A = T := by
    refine Subset.antisymm (insert_subset hxt hT.2.1) ?_
    intro z hz
    by_cases h : z = x
    · exact Or.inl h
    exact Or.inr (he ⟨hz, h⟩)
  refine ⟨x, hT.1.1 hxt, hxa, ?_⟩
  rw [ht]
  exact ⟨hT.1, hx⟩

#print axioms HullClosed.extend
end
end KiwiLean.P9a
