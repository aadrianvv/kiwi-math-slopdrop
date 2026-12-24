module

public import KiwiLean.P6a.GraphEntropyBasic

/-! Violations of the clique constraints at a given rank. -/

@[expose] public section
namespace KiwiLean.P6a
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The cliques of size `r` with total weight greater than one. -/
def badCliques (G : SimpleGraph V) (a : V → ℝ) (r : ℕ) : Finset (Finset V) := by
  classical
  exact ((univ : Finset V).powersetCard r).filter
    fun S => G.IsClique (S : Set V) ∧ 1 < ∑ i ∈ S, a i

@[simp] theorem mem_badCliques {G : SimpleGraph V} {a : V → ℝ} {r : ℕ} {S : Finset V} :
    S ∈ badCliques G a r ↔ S.card = r ∧ G.IsClique (S : Set V) ∧ 1 < ∑ i ∈ S, a i := by
  classical
  simp [badCliques, mem_powersetCard]

end
end KiwiLean.P6a
