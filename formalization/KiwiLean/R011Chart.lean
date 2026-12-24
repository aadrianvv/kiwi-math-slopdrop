import KiwiLean.R011GroundBound

namespace KiwiLean.R011
open Finset
variable {α : Type} [DecidableEq α]

def bit (a : Finset α) (x : α) : ℝ := if x ∈ a then 1 else 0

structure Chart (s : Finset α) (A : Finset (Finset α)) (I : Finset α)
    (w : α → α → ℝ) (b : α → ℝ) : Prop where
  sub : I ⊆ s
  repr : ∀ a ∈ A, ∀ j ∈ s, bit a j = b j + ∑ i ∈ a ∩ I, w j i
  pivot : ∀ j ∈ I, ∀ i ∈ I, w j i = if i = j then 1 else 0
  independent : ∀ (u : α → ℝ) (c : ℝ), (∀ a ∈ A, c + ∑ i ∈ a ∩ I, u i = 0) → ∀ i ∈ I, u i = 0

def Maj (s : Finset α) (A : Finset (Finset α)) :=
  ∀ x ∈ s, A.card < 2 * (A.filter (fun a => x ∈ a)).card

def Cross (A B : Finset (Finset α)) (t : ℕ) :=
  ∀ a ∈ A, ∀ b ∈ B, (a ∩ b).card = t

def OnGround (s : Finset α) (A : Finset (Finset α)) := ∀ a ∈ A, a ⊆ s

end KiwiLean.R011
