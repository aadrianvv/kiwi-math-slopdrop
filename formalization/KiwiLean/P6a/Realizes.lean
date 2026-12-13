module

public import KiwiLean.P6a.Poset

/-! The two counts attached to each finite poset. -/
@[expose] public section
namespace KiwiLean.P6a
open Finset
noncomputable section

/-- Each comparable unordered pair occurs in its unique increasing order. -/
def comparisons (V : Type) [Fintype V] [PartialOrder V] : ℕ := by
  classical
  exact #{ij : V × V | ij.1 < ij.2}

def Realizes (n c e : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : PartialOrder V),
    Fintype.card V = n ∧ comparisons V = c ∧ extensions V = e

end
end KiwiLean.P6a
