module

public import KiwiLean.P5a.LawDriftForest
public import KiwiLean.P5a.AllocationScore
public import KiwiLean.P5a.StackLaw
public import KiwiLean.P5a.TreeGeneration
import Mathlib.Probability.HasLawExists

/-!
# The local split on genuine geometric Galton–Watson forests

Take an iid grid of trees of depth a. The counts at depth a drive the
algorithm. Stacking the rows recovers the parent law, and the unused trees
allocated to a child have the original law even given the allocation.
-/

@[expose] public section
namespace KiwiLean.P5a.Forest
open Query ProbabilityTheory MeasureTheory Real Finset

theorem scored_forest {B D δ : ℝ} {k m a h j r : ℕ}
    (hB : 0 ≤ B) (w : Regime D k m a h δ) (hj : k = 2 ^ j) (hr : a = 2 ^ r) :
    Nonempty (ScoredArray w (dyadicScore (expected B) (j+r) m)
      (dyadicScore (expected B) r)) := by
  obtain ⟨Ω, space, μ, X, hm, hl, hi, hp⟩ := exists_iid Grid (treeLaw a).toMeasure
  let size := fun t : Tree => (generation a [t]).length
  have hs : Measurable size := measurable_of_countable _
  let Z := fun p => size ∘ X p
  have hz : iIndepFun Z μ := hi.comp (fun _ => size) (fun _ => hs)
  have hmz : ∀ p, Measurable (Z p) := fun p => hs.comp (hm p)
  have hlz (p : Grid) (l : ℕ) : μ.real {ω | Z p ω = l} = generationMass a l := by
    exact ((hl p).measureReal_eq (p := fun t => size t = l)
      (Set.to_countable _).measurableSet).trans (treeLaw_generation a l)
  have hstack := stack_law hi hm hl 0 k m
  have hint := integrable_capped_score hB (k*a) m
  refine scoredArray_of_total (F := expected B) w hj hr hz hmz hlz ?_
  exact (w.window.expected_child_scores_le_stack hB (show threshold k m ≤ _ from le_refl _)
    hm hi hl (row_law hi hm hl) (integrable_capped_score hB a)
    (hstack.integrable_comp hint)).trans_eq (hstack.integral_comp hint.aestronglyMeasurable)

theorem split_comparison {W : ℝ} (hW : 1 ≤ W) :
    SplitComparison W (dyadicScore (expected (2 * (log W) ^ (3 / 2 : ℝ)))) where
  roots _ _ _ hd := density_le_expected hd
  arrays _ _ _ _ _ _ _ _ _ w := scored_forest
    (by have := log_nonneg hW; positivity) w rfl rfl

end KiwiLean.P5a.Forest
