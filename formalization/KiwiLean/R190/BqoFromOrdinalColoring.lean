import KiwiLean.R190.BarrierFiniteCoordinates
import KiwiLean.R190.FiniteOrdinalColoring
import Mathlib.Order.Antisymmetrization
import Mathlib.Order.WellQuasiOrder

/-!
# From an ordinal coloring to the R190 countable BQO partition

The dimension is allowed to vary between colors, and each fiber has
its inherited order. The quasi-order step uses the ordinary
antisymmetrization by mutual comparability.
-/

set_option autoImplicit false

universe u

namespace KiwiLean.R190

/-- Every colored fiber is bqo in its inherited order. -/
theorem FiniteOrdinalColoring.bqoFibers {α : Type u} [Preorder α]
    (C : FiniteOrdinalColoring α) (c : ℕ) : BetterQuasiOrderedLE {x // C.color x = c} :=
  betterQuasiOrderedLE_of_reflects_ordinal_coordinates (C.coordinates c) (C.reflects c)

/-- Apart from possible empty indexed pieces, the fibers are a
countable partition, not just a cover. -/
theorem FiniteOrdinalColoring.exists_bqo_partition {α : Type u} [Preorder α]
    (C : FiniteOrdinalColoring α) :
    ∃ piece : ℕ → Set α, (⋃ c, piece c) = Set.univ ∧
      Pairwise (fun c d => Disjoint (piece c) (piece d)) ∧
      ∀ c, BetterQuasiOrderedLE (piece c) := by
  refine ⟨fun c => {x | C.color x = c}, ?_, ?_, C.bqoFibers⟩
  · ext x
    simp
  · intro c d different
    exact Set.disjoint_left.mpr (fun _ inC inD => different (inC.symm.trans inD))

/-- The representative sequence of a sequence in the poset quotient
inherits an increasing pair from the original quasi-order. -/
theorem wqo_antisymmetrization (α : Type u) [Preorder α] [WellQuasiOrderedLE α] :
    WellQuasiOrderedLE (Antisymmetrization α (· ≤ ·)) := by
  constructor
  intro f
  obtain ⟨i, j, earlier, compares⟩ :=
    wellQuasiOrdered_le (fun n => ofAntisymmetrization (· ≤ ·) (f n))
  exact ⟨i, j, earlier, ofAntisymmetrization_le_ofAntisymmetrization_iff.mp compares⟩

/-- Pull back the colors and the same coordinates through the exact
comparison equivalence for the poset quotient. -/
def FiniteOrdinalColoring.ofAntisymmetrization {α : Type u} [Preorder α]
    (C : FiniteOrdinalColoring (Antisymmetrization α (· ≤ ·))) : FiniteOrdinalColoring α where
  color := fun x => C.color (toAntisymmetrization (· ≤ ·) x)
  dimension := C.dimension
  positive := C.positive
  coordinates := fun c x => C.coordinates c ⟨toAntisymmetrization (· ≤ ·) x.1, x.2⟩
  reflects := fun c x y compares =>
    toAntisymmetrization_le_toAntisymmetrization_iff.mp
      (C.reflects c ⟨toAntisymmetrization (· ≤ ·) x.1, x.2⟩
        ⟨toAntisymmetrization (· ≤ ·) y.1, y.2⟩ compares)

end KiwiLean.R190
