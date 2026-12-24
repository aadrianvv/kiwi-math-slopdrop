import KiwiLean.R190.PartialOrderDecomposition
import KiwiLean.R190.BqoFromOrdinalColoring

/-!
# The Abraham–Bonnet–Kubiś decomposition

An arbitrary well-quasi-order has a countable partition into
better-quasi-ordered pieces. The finite ordinal-coordinate strengthening
also pulls back from the antisymmetrization.
-/

namespace KiwiLean.R190

universe u

theorem finite_ordinal_coloring_of_wqo (α : Type u) [Preorder α] [WellQuasiOrderedLE α] :
    Nonempty (FiniteOrdinalColoring α) := by
  let : WellQuasiOrderedLE (Antisymmetrization α (· ≤ ·)) := wqo_antisymmetrization α
  obtain ⟨C⟩ := PartialOrderDecomposition.finite_ordinal_coloring_exists
    (Antisymmetrization α (· ≤ ·))
  exact ⟨C.ofAntisymmetrization⟩

/-- Countably many pairwise disjoint pieces, carrying the original
comparison and covering every element, in every universe. -/
theorem abk_decomposition (α : Type u) [Preorder α] [WellQuasiOrderedLE α] :
    ∃ piece : ℕ → Set α, (⋃ c, piece c) = Set.univ ∧
      Pairwise (fun c d => Disjoint (piece c) (piece d)) ∧
      ∀ c, BetterQuasiOrderedLE (piece c) := by
  obtain ⟨C⟩ := finite_ordinal_coloring_of_wqo α
  exact C.exists_bqo_partition

end KiwiLean.R190
