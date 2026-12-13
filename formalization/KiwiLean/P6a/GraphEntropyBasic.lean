module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! The clique constraints and the certificate from tight cliques. -/
@[expose] public section
namespace KiwiLean.P6a
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Probability of nonadjacency for two independent uniform vertices.
This includes the diagonal. -/
def density (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ((univ.filter fun ij : V × V => ¬ G.Adj ij.1 ij.2).card : ℝ) / (Fintype.card V : ℝ)^2

/-- The nonnegativity condition is kept separate from the clique inequalities. -/
def Feasible (G : SimpleGraph V) (x : V → ℝ) : Prop :=
  ∀ S : Finset V, G.IsClique (S : Set V) → ∑ i ∈ S, x i ≤ 1

/-- Probability law on tight cliques with the prescribed vertex marginals. -/
structure TightLaw (G : SimpleGraph V) (x : V → ℝ) (w : Finset V → ℝ) : Prop where
  pos : ∀ i, 0 < x i
  feasible : Feasible G x
  nonneg : ∀ S, 0 ≤ w S
  total : ∑ S, w S = 1
  tight : ∀ S, 0 < w S → G.IsClique (S : Set V) ∧ ∑ i ∈ S, x i = 1
  marginal : ∀ i, (∑ S : Finset V, if i ∈ S then w S else 0) * x i =
    1 / (Fintype.card V : ℝ)

end
end KiwiLean.P6a
