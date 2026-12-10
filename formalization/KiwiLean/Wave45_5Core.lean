module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section
namespace KiwiLean.Wave45_5

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def edgeWeight : Sym2 V → ℕ :=
  Sym2.lift ⟨fun x y => min (G.degree x) (G.degree y), fun _ _ => min_comm _ _⟩

def specialty : ℕ := ∑ e ∈ G.edgeFinset, edgeWeight G e

def answer (m : ℕ) : ℕ :=
  ([34,38,48,49,53,60,64,69,78,82,87,93,98,103,112,117,122,127,132,137,0,151,155] : List ℕ)[m-10]?.getD 0

def InRange (m : ℕ) : Prop := 10 ≤ m ∧ m ≤ 32 ∧ m ≠ 30

end KiwiLean.Wave45_5
