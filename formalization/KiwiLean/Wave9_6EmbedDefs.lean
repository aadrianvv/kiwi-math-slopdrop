module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! Actual cycles, their vertex color changes, and prescribed-endpoint paths. -/
public section
namespace KiwiLean.Wave9_6

/-- Number of color changes around the cyclic vertex sequence. The change
between edges i and i+1 occurs at the intervening vertex i+1. -/
@[expose] def CycleColorChanges {α : Type*} {n : ℕ}
    (color : α → α → Fin 3) (v : Fin n → α) : ℕ :=
  (Finset.univ.filter fun i =>
    color (v i) (v (finRotate n i)) ≠
      color (v (finRotate n i)) (v (finRotate n (finRotate n i)))).card

/-- A genuine simple cycle of the specified order in the complete graph,
with at most two color changes. -/
@[expose] def HasFewChangeCycle {α : Type*} (color : α → α → Fin 3) (n : ℕ) : Prop :=
  3 ≤ n ∧ ∃ v : Fin n → α, Function.Injective v ∧ CycleColorChanges color v ≤ 2

/-- A simple path of a prescribed edge length and endpoints, confined to
the supplied vertex set. -/
@[expose] def HasPathIn {α : Type*} (E : α → α → Prop) (s : Finset α)
    (u v : α) (len : ℕ) : Prop :=
  ∃ l : List α, l.length = len+1 ∧ l.Nodup ∧ l.IsChain E ∧
    l.head? = some u ∧ l.getLast? = some v ∧ ∀ x ∈ l, x ∈ s

end KiwiLean.Wave9_6
