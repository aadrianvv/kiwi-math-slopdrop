import KiwiLean.R418.SingletonCut
import Mathlib.Data.Fin.Tuple.Basic

/-! Common semantic interface between extraction from a genuinely
nontrivial pair of parameters and the corrected-BL diagonal argument.
Indices are integers; all entries/parameters are in the original group
domain, and all indiscernibility claims are finite group transports. -/
namespace KiwiLean.R418
variable {α : Type*}

structure DiagonalMarkerFamily [DecidableEq α] (G : Subgroup (Equiv.Perm α)) (F : Finset α) where
  width : ℕ
  row : ℤ → Fin width → α
  tag : ℤ → α
  base : α
  test : (Fin width → α) → α → α → Prop
  invariant : ∀g : G, (∀x∈F,g.val x=x) → ∀r b c, test (g.val ∘ r) (g.val b) (g.val c) ↔ test r b c
  paired : TupleRowIndiscernible G (insert base F) (fun i => Fin.snoc (row i) (tag i))
  over_tag : ∀j, TupleRowIndiscernible G (insert (tag j) F) row
  diagonal : ∀i j, test (row i) (tag j) base ↔ i=j
  functional : ∀ (c : α) (j r s : ℤ), test (row r) (tag j) c → test (row s) (tag j) c → r=s

end KiwiLean.R418
