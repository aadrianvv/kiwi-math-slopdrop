import Mathlib.Logic.Encodable.Basic
import Mathlib.SetTheory.Ordinal.Rank

/-!
# Countable colorings with finite ordinal coordinates

The dimension is fixed on a color, but may vary between colors.
Only joint reflection of the inherited order is assumed. We use
ranks of pulled-back well-orders to keep the ordinal codomain in
the universe of the actual color fiber.
-/

set_option autoImplicit false

universe u v

namespace KiwiLean.R190

structure FiniteOrdinalColoring (α : Type u) [LE α] where
  color : α → ℕ
  dimension : ℕ → ℕ
  positive : ∀ c, 0 < dimension c
  coordinates : (c : ℕ) → {x // color x = c} → Fin (dimension c) → Ordinal.{u}
  reflects : ∀ c (x y : {x // color x = c}),
    (∀ j, coordinates c x j ≤ coordinates c y j) → x ≤ y

namespace FiniteOrdinalColoring

/-- Countable orders have singleton fibers and one constant coordinate. -/
noncomputable def of_countable (α : Type u) [Preorder α] [Countable α] :
    FiniteOrdinalColoring α := by
  let color := Classical.choose (exists_injective_nat α)
  have injective : Function.Injective color := Classical.choose_spec (exists_injective_nat α)
  exact
    { color := color
      dimension := fun _ => 1
      positive := fun _ => Nat.one_pos
      coordinates := fun _ _ _ => 0
      reflects := fun _ x y _ => le_of_eq (Subtype.ext (injective (x.2.trans y.2.symm))) }

end FiniteOrdinalColoring

/-- Rank only the order induced by the values on the source type.
The well-ordered target may live in a higher universe. -/
noncomputable def coordinateRank {α : Type u} {β : Type v} [LinearOrder β] [WellFoundedLT β]
    (value : α → β) (x : α) : Ordinal.{u} :=
  letI : WellFounded (fun a b => value a < value b) := InvImage.wf value wellFounded_lt
  WellFounded.rank (fun a b => value a < value b) x

theorem coordinateRank_reflects {α : Type u} {β : Type v} [LinearOrder β] [WellFoundedLT β]
    (value : α → β) {x y : α} (compares : coordinateRank value x ≤ coordinateRank value y) :
    value x ≤ value y := by
  let : WellFounded (fun a b => value a < value b) := InvImage.wf value wellFounded_lt
  exact le_of_not_gt (fun h => not_lt_of_ge compares (WellFounded.rank_lt_of_rel h))

end KiwiLean.R190
