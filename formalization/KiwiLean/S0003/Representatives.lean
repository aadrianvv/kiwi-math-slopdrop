import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Data.Finset.Max
/-! Reduction from literal continuum coverage to the vacancy representatives
of a finite labelled net. Distinct indices may denote the same point. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Finset Set

/-- All of the named target lies within radius r of some point actually visited. -/
def covered {X : Type*} [PseudoMetricSpace X] (target visited : Set X) (r : ℝ) : Prop :=
  ∀ x ∈ target, ∃ y ∈ visited, dist x y ≤ r

/-- A true vacancy is kept unless there is an earlier vacant label nearby.
The spatial neighborhood excludes no label solely because its image is duplicated. -/
def representatives {I X : Type*} [LinearOrder I] [PseudoMetricSpace X]
    (labels : Finset I) (site : I → X) (visited : Set X) (r range : ℝ) : Finset I := by
  classical
  exact labels.filter fun i =>
    (¬ ∃ y ∈ visited, dist (site i) y ≤ r) ∧
    ∀ j ∈ labels, j < i → dist (site j) (site i) ≤ range →
      ∃ y ∈ visited, dist (site j) y ≤ r

theorem mem_representatives {I X : Type*} [LinearOrder I] [PseudoMetricSpace X]
    {labels : Finset I} {site : I → X} {visited : Set X} {r range : ℝ} {i : I} :
    i ∈ representatives labels site visited r range ↔
    i ∈ labels ∧ (¬ ∃ y ∈ visited, dist (site i) y ≤ r) ∧
    ∀ j ∈ labels, j < i → dist (site j) (site i) ≤ range →
      ∃ y ∈ visited, dist (site j) y ≤ r := by
  classical
  simp only [representatives, mem_filter]

theorem representatives_eq_empty_iff {I X : Type*} [LinearOrder I] [PseudoMetricSpace X]
    (labels : Finset I) (site : I → X) (visited : Set X) (r range : ℝ) :
    representatives labels site visited r range = ∅ ↔
    ∀ i ∈ labels, ∃ y ∈ visited, dist (site i) y ≤ r := by
  classical
  constructor
  · intro empty i hi
    by_contra no
    let bad := labels.filter fun j => ¬ ∃ y ∈ visited, dist (site j) y ≤ r
    have bi : i ∈ bad := mem_filter.mpr ⟨hi,no⟩
    have non : bad.Nonempty := ⟨i,bi⟩
    let a := bad.min' non
    have ha : a ∈ bad := min'_mem bad non
    have aRep : a ∈ representatives labels site visited r range := by
      refine mem_representatives.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2,?_⟩
      intro j hj lt _
      by_contra fail
      have bj : j ∈ bad := mem_filter.mpr ⟨hj,fail⟩
      exact (not_lt_of_ge (min'_le bad j bj)) lt
    rw [empty] at aRep
    simp at aRep
  · intro all
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have h := mem_representatives.mp hi
    exact h.2.1 (all i h.1)

theorem representatives_separated {I X : Type*} [LinearOrder I] [PseudoMetricSpace X]
    {labels : Finset I} {site : I → X} {visited : Set X} {r range : ℝ} {i j : I}
    (hi : i ∈ representatives labels site visited r range)
    (hj : j ∈ representatives labels site visited r range) (ne : i ≠ j) :
    range < dist (site i) (site j) := by
  have a := mem_representatives.mp hi
  have b := mem_representatives.mp hj
  apply lt_of_not_ge
  intro near
  rcases ne.lt_or_gt with lt|gt
  · exact a.2.1 (b.2.2 i a.1 lt near)
  · exact b.2.1 (a.2.2 j b.1 gt ((dist_comm (site j) (site i)).trans_le near))

theorem grid_cover_sandwich {I X : Type*} [LinearOrder I] [PseudoMetricSpace X]
    (labels : Finset I) (site : I → X) (target visited : Set X) (r h range : ℝ)
    (inside : ∀ i ∈ labels, site i ∈ target)
    (net : ∀ x ∈ target, ∃ i ∈ labels, dist x (site i) ≤ h) :
    (representatives labels site visited (r-h) range = ∅ → covered target visited r) ∧
    (covered target visited r → representatives labels site visited r range = ∅) := by
  constructor
  · intro hz x hx
    obtain ⟨i,hi,close⟩ := net x hx
    obtain ⟨y,hy,hit⟩ := (representatives_eq_empty_iff ..).mp hz i hi
    exact ⟨y,hy,(dist_triangle x (site i) y).trans ((add_le_add close hit).trans_eq (by ring))⟩
  · intro C
    apply (representatives_eq_empty_iff ..).mpr
    exact fun i hi => C _ (inside i hi)

#print axioms representatives_eq_empty_iff
#print axioms representatives_separated
#print axioms grid_cover_sandwich
end KiwiLean.S0003
