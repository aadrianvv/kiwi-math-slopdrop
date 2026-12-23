import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Literal structural condition for the two-way asymptotic stability
theorem, on arbitrary finite vertex types with order tending to infinity.
A lost slot is an ordered nonedge inside C, including the diagonal: this
is exactly |C| plus twice its number of missing unordered clique edges. -/
namespace KiwiLean.S0007
open Finset Filter
open scoped Topology
universe u

noncomputable def lostSlots {V : Type*} (G : SimpleGraph V) (C : Finset V) : ℕ := by
  classical exact ∑ x ∈ C, (C.filter (fun y => ¬G.Adj x y)).card

def IsSetDistance {V : Type*} (G : SimpleGraph V) (A B : Finset V) (D : ℕ) : Prop :=
  (∃ a ∈ A, ∃ b ∈ B, D=G.dist a b) ∧ ∀ x ∈ A, ∀ y ∈ B, D ≤ G.dist x y

/-- The witness sets and distance need only be genuine eventually, so
there is no non-mathematical obstruction on initial graphs of small order. -/
structure NearCliquePair {V : ℕ→Type u} [∀ i,Fintype (V i)] (G : (i : ℕ)→SimpleGraph (V i)) where
  left : (i : ℕ) → Finset (V i)
  right : (i : ℕ) → Finset (V i)
  sep : ℕ → ℕ
  geometry : ∀ᶠ i in atTop, Disjoint (left i) (right i) ∧ IsSetDistance (G i) (left i) (right i) (sep i)
  leftSize : Tendsto (fun i => ((left i).card:ℝ)/(Fintype.card (V i):ℝ)) atTop (𝓝 (1/3:ℝ))
  rightSize : Tendsto (fun i => ((right i).card:ℝ)/(Fintype.card (V i):ℝ)) atTop (𝓝 (1/3:ℝ))
  distance : Tendsto (fun i => (sep i:ℝ)/(Fintype.card (V i):ℝ)) atTop (𝓝 (1/3:ℝ))
  leftMissing : Tendsto (fun i => (lostSlots (G i) (left i):ℝ)/(Fintype.card (V i):ℝ)^2) atTop (𝓝 0)
  rightMissing : Tendsto (fun i => (lostSlots (G i) (right i):ℝ)/(Fintype.card (V i):ℝ)^2) atTop (𝓝 0)

end KiwiLean.S0007
