import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.Compact

/-! # R405: compact basepoint control for lifts through the disk

The inverse image of a compact set under an infinite covering need not be compact.
What the argument needs, and what is proved here, is one compact set of *chosen*
representatives meeting every fiber over that compact set. -/

namespace KiwiLean.R405
open Set Filter Topology Function Metric

theorem compact_representatives_of_open {X E : Type*} [TopologicalSpace X]
    [TopologicalSpace E] [WeaklyLocallyCompactSpace E] (p : E → X) (hop : IsOpenMap p)
    (hs : Surjective p) {K : Set X} (hK : IsCompact K) : ∃ L : Set E, IsCompact L ∧ K ⊆ p '' L := by
  classical
  choose L hLc hLn using fun e : E => exists_compact_mem_nhds e
  have hc : K ⊆ ⋃ e : E, p '' interior (L e) := by
    intro x _
    obtain ⟨e,rfl⟩ := hs x
    exact mem_iUnion.mpr ⟨e,e,mem_interior_iff_mem_nhds.mpr (hLn e),rfl⟩
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover (fun e => p '' interior (L e)) (fun _ => hop _ isOpen_interior) hc
  refine ⟨⋃ e∈t, L e,t.isCompact_biUnion (fun e _ => hLc e),?_⟩
  intro x hx
  obtain ⟨e,he,v,hv,hpv⟩ := mem_iUnion₂.mp (ht hx)
  exact ⟨v,mem_iUnion₂.mpr ⟨e,he,interior_subset hv⟩,hpv⟩

/-- All maps from the simply connected source get honest continuous covering lifts;
their basepoints lie in one smaller Euclidean disk rather than escaping toward |z|=1. -/
theorem compactly_pinned_covering_lifts {X D : Type*} [TopologicalSpace X]
    [TopologicalSpace D] [SimplyConnectedSpace D] [LocallyPathConnectedSpace D]
    (p : ball (0:ℂ) 1 → X) (hp : IsCoveringMap p) (hps : Surjective p)
    (F : ℕ → C(D,X)) (c : D) {K : Set X} (hK : IsCompact K) (hpin : ∀ n, F n c∈K) :
    ∃ ρ : ℝ, ρ<1 ∧ ∃ H : ℕ → C(D,ball (0:ℂ) 1),
      (∀ n, p ∘ H n = F n) ∧ (∀ n, ‖(H n c : ℂ)‖≤ρ) := by
  classical
  let : LocallyCompactSpace (ball (0:ℂ) 1) := isOpen_ball.locallyCompactSpace
  obtain ⟨L,hL,hcov⟩ := compact_representatives_of_open p hp.isOpenMap hps hK
  choose e he heq using fun n => hcov (hpin n)
  obtain ⟨v,hv,hm⟩ := hL.exists_isMaxOn ⟨e 0,he 0⟩ (continuous_norm.comp continuous_subtype_val).continuousOn
  choose H hH using fun n => (hp.existsUnique_continuousMap_lifts (F n) c (e n) (heq n)).exists
  refine ⟨‖(v:ℂ)‖,mem_ball_zero_iff.mp v.2,H,fun n => (hH n).2,?_⟩
  intro n
  rw [(hH n).1]
  exact hm (he n)

#print axioms compactly_pinned_covering_lifts
end KiwiLean.R405