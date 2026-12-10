module

public import Mathlib.Data.Finset.Card

public section
namespace KiwiLean.Wave32_3

variable {α : Type*} [DecidableEq α]

@[expose] def Resolves (L : Finset (Finset α)) : Prop :=
  ∀ A B : Finset α, A.card = 3 → B.card = 3 →
    (∀ l ∈ L, (A ∩ l).card = (B ∩ l).card) → A = B

@[expose] def TripleFamily (L : Finset (Finset α)) : Prop :=
  ∀ l ∈ L, l.card = 3

end KiwiLean.Wave32_3
