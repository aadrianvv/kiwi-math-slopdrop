module

public import KiwiLean.P6a.Grid

/-! The comparability graph and the order polynomial of a poset. -/
@[expose] public section
namespace KiwiLean.P6a
open Finset
noncomputable section

def compGraph (V : Type) [PartialOrder V] : SimpleGraph V where
  Adj u v := u < v ∨ v < u
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => h.elim (lt_irrefl _) (lt_irrefl _)⟩

@[simp] theorem compGraph_adj {V : Type} [PartialOrder V] {u v : V} :
    (compGraph V).Adj u v ↔ u < v ∨ v < u := Iff.rfl

def orders (V : Type) [Fintype V] [DecidableEq V] [PartialOrder V] (k : ℕ) :
    Finset (V → ℕ) := by
  classical
  exact (Fintype.piFinset (fun _ : V => range (k+1))).filter Monotone

variable {V : Type} [Fintype V] [DecidableEq V] [PartialOrder V]

@[simp] theorem mem_orders {f : V → ℕ} {k : ℕ} :
    f ∈ orders V k ↔ Monotone f ∧ ∀ i, f i ≤ k := by
  classical
  simp [orders, Fintype.mem_piFinset, and_comm]

/-- A linear extension assigns distinct ranks from 0 to n−1. -/
def extensions (V : Type) [Fintype V] [DecidableEq V] [PartialOrder V] : ℕ := by
  classical
  exact ((orders V (Fintype.card V - 1)).filter Function.Injective).card

end
end KiwiLean.P6a
