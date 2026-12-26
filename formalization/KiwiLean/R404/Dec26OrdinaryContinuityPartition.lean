import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic.Linarith

/-! A countable partition with small cells and null boundaries for the
specified limit law. Avoid just countably many atom radii simultaneously
for all centres; no locally compact or totally bounded ambient space. -/
noncomputable section
namespace KiwiLean.R404.OrdinaryCouple
open TopologicalSpace Set Metric MeasureTheory
open scoped ENNReal Function

theorem continuity_partition {E : Type*} [MetricSpace E] [SeparableSpace E]
    [Nonempty E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [SFinite μ]
    {ε : ℝ} (pos : 0 < ε) : ∃ C : ℕ → Set E, (∀ j, MeasurableSet (C j)) ∧
    Pairwise (Disjoint on C) ∧ (⋃ j, C j) = univ ∧ (∀ j, μ (frontier (C j)) = 0) ∧
    ∀ j, ∀ x ∈ C j, ∀ y ∈ C j, dist x y < ε := by
  obtain ⟨x, dense⟩ := exists_dense_seq E
  let bad (j : ℕ) : Set ℝ := {r | 0 < μ {z | dist z (x j) = r}}
  have count : (⋃ j, bad j).Countable := countable_iUnion
    (fun j => Measure.countable_meas_level_set_pos (measurable_id.dist (measurable_const (a:=x j))))
  obtain ⟨r, hr, bounds⟩ := (count.dense_compl ℝ).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (show ε / 4 < ε / 2 by linarith))
  have rp : 0 < r := by linarith only [bounds.1,pos]
  let B (j : ℕ) := ball (x j) r
  have Bnull (j : ℕ) : μ (frontier (B j)) = 0 := by
    refine measure_mono_null frontier_ball_subset_sphere ?_
    exact not_lt.mp (fun h => hr (mem_iUnion.mpr ⟨j,h⟩)) |> bot_unique
  have null (j : ℕ) : μ (frontier (disjointed B j)) = 0 := by
    apply disjointedRec (p := fun s : Set E => μ (frontier s) = 0) (f := B) _ (Bnull j)
    intro s i hs
    rw [Set.sdiff_eq]
    apply measure_mono_null ((frontier_inter_subset s (B i)ᶜ).trans
      (union_subset_union inter_subset_left inter_subset_right))
    rw [frontier_compl]
    exact measure_union_null hs (Bnull i)
  refine ⟨disjointed B,MeasurableSet.disjointed (fun _ => measurableSet_ball),
    disjoint_disjointed B,?_,null,?_⟩
  · rw [iUnion_disjointed,Set.eq_univ_iff_forall]
    intro z
    obtain ⟨j,h⟩ := dense.exists_dist_lt z rp
    exact mem_iUnion.mpr ⟨j,h⟩
  · intro j a ha b hb
    have le' := disjointed_subset B j
    have ha' : dist a (x j) < r := le' ha
    have hb' : dist b (x j) < r := le' hb
    calc dist a b ≤ dist a (x j) + dist b (x j) := dist_triangle_right _ _ _
         _ < ε := by linarith only [ha',hb',bounds.2]

#print axioms continuity_partition
end KiwiLean.R404.OrdinaryCouple
end
