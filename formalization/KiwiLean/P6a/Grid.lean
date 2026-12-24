module

public import KiwiLean.P6a.GraphEntropyBasic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Pi

/-! Discrete dilates of the clique polytope. -/
@[expose] public section
namespace KiwiLean.P6a
open Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

abbrev dropVertex (G : SimpleGraph V) (i : V) := G.induce {j | j ≠ i}

def grid (G : SimpleGraph V) (k : ℕ) : Finset (V → ℕ) := by
  classical
  exact (Fintype.piFinset (fun _ : V => range (k+1))).filter
    (fun z => ∀ S : Finset V, G.IsClique (S : Set V) → ∑ i ∈ S, z i ≤ k)

@[simp] theorem mem_grid {G : SimpleGraph V} {k : ℕ} {z : V → ℕ} :
    z ∈ grid G k ↔ ∀ S : Finset V, G.IsClique (S : Set V) → ∑ i ∈ S, z i ≤ k := by
  classical
  rw [grid,mem_filter,and_iff_right_iff_imp]
  intro h
  apply Fintype.mem_piFinset.mpr
  intro i
  have hc : G.IsClique (({i} : Finset V) : Set V) := by simp
  simpa using h {i} hc

theorem grid_mono (G : SimpleGraph V) {k l : ℕ} (h : k ≤ l) : grid G k ⊆ grid G l :=
  fun _ hz => mem_grid.mpr fun S hS => (mem_grid.mp hz S hS).trans h

def GridLower (G : SimpleGraph V) (a : ℝ) : Prop :=
  ∃ L : ℕ, ∀ k : ℕ, a * (k:ℝ)^(Fintype.card V) ≤ ((grid G (k+L)).card:ℝ)

def GridUpper (G : SimpleGraph V) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in Filter.atTop,
    ((grid G k).card : ℝ) / (k:ℝ)^(Fintype.card V) ≤ b + ε

end
end KiwiLean.P6a
