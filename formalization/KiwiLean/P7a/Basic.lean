module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! Graph parameters for the Erdős–Rothschild book problem. -/
@[expose] public section
namespace KiwiLean.P7a
open Finset
noncomputable section

def size (V : Type) [Fintype V] : ℝ := Fintype.card V

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def edges : ℝ := G.edgeFinset.card
def deg (v : V) : ℝ := G.degree v
def codeg (x y : V) : ℝ := (G.neighborFinset x ∩ G.neighborFinset y).card

def BookBound (b : ℝ) : Prop := ∀ x y, G.Adj x y → codeg G x y ≤ b
def Covered : Prop := ∀ x y, G.Adj x y → 1 ≤ codeg G x y

def Attains (n : ℕ) (m b : ℝ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
    Fintype.card W = n ∧ Covered H ∧ m < edges H ∧ BookBound H b

structure Core (A B S : Finset V) (f : ℝ) : Prop where
  ab : Disjoint A B
  as_ : Disjoint A S
  bs : Disjoint B S
  all : A ∪ B ∪ S = univ
  indA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y
  indB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y
  small : (S.card : ℝ) ≤ 100 * f
  low : ∀ v ∈ S, deg G v ≤ 2 * size V / 5

end
end KiwiLean.P7a
