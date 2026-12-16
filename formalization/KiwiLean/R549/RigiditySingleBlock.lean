import KiwiLean.R549.RigidityBoundary

/-!
# R549: strict loss at a single complete-block order

At order `2d` every singleton leaves exactly `d-1` available vertices.
A triangle creates an edge in one singleton's residual graph, so at
least one candidate of every size `2,...,d-1` is missing there. The
marked identity carries this to the actual global coefficient; no
polynomial-envelope inequality is assumed.
-/

set_option autoImplicit false

open scoped BigOperators
open Finset

namespace KiwiLean.R549

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- An induced residual edge spoils at least one candidate of every size
that can accommodate its two endpoints. -/
theorem extensionCount_lt_choose_of_residualEdge (S : Finset V) {k : ℕ}
    (two : 2 ≤ k) (enough : k ≤ (residual G S).card)
    (edgeCount : 0 < internalEdgeCount G (residual G S)) :
    extensionCount G S k < (residual G S).card.choose k := by
  obtain ⟨a, ha, b, hb, edge⟩ :=
    (internalEdgeCount_pos_iff_adj_in G _).mp edgeCount
  have pairIn : ({a, b} : Finset V) ⊆ residual G S := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact ha
    · exact hb
  have pairCard : ({a, b} : Finset V).card ≤ k := by
    simpa only [Finset.card_insert_of_notMem
      (show a ∉ ({b} : Finset V) by simpa only [Finset.mem_singleton] using G.ne_of_adj edge),
      Finset.card_singleton] using two
  obtain ⟨T, pairSub, residualSub, cardT⟩ :=
    Finset.exists_subsuperset_card_eq pairIn pairCard enough
  have invalid : ¬ G.IsIndepSet (T : Set V) := by
    intro independent
    exact (independent_iff_noAdj G).mp independent a
      (pairSub (by simp)) b (pairSub (by simp)) edge
  rw [← Finset.card_powersetCard]
  apply Finset.card_lt_card
  apply Finset.filter_ssubset.mpr
  exact ⟨T, Finset.mem_powersetCard.mpr ⟨residualSub, cardT⟩, invalid⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem singletonIndependent (v : V) : G.IsIndepSet (({v} : Finset V) : Set V) := by
  apply (independent_iff_noAdj G).mpr
  intro a ha b hb
  simp only [Finset.mem_singleton] at ha hb
  subst a b
  exact G.irrefl

omit [DecidableEq V] in
private theorem boundary_card_singleton {d : ℕ} (regular : G.IsRegularOfDegree d) (v : V) :
    (boundary G {v}).card = d := by
  have same : boundary G {v} = G.neighborFinset v := by
    ext a
    simp [mem_boundary, G.mem_neighborFinset]
  rw [same, G.card_neighborFinset_eq_degree, regular.degree_eq]

private theorem residual_card_singleton_of_twice_degree {d : ℕ}
    (regular : G.IsRegularOfDegree d) (order : Fintype.card V = 2 * d) (v : V) :
    (residual G {v}).card = d - 1 := by
  have cards := card_partition G {v} (singletonIndependent G v)
  rw [Finset.card_singleton, boundary_card_singleton G regular v, order] at cards
  omega

/-- At the single-block order `2d`, the edge counts in a singleton's
open neighborhood and its residual graph are equal. -/
theorem singleton_residual_edges_eq_boundary_of_twice_degree {d : ℕ}
    (regular : G.IsRegularOfDegree d) (order : Fintype.card V = 2 * d) (v : V) :
    internalEdgeCount G (residual G {v}) = internalEdgeCount G (boundary G {v}) := by
  have degreeSum := residual_degree_ledger G {v} regular (singletonIndependent G v)
  rw [boundary_card_singleton G regular v, order] at degreeSum
  push_cast at degreeSum
  have degreeTerm : (2 * (d : ℤ) - 2 * d) = 0 := by omega
  rw [degreeTerm, mul_zero, zero_add] at degreeSum
  have naturalSum :
      (∑ w ∈ residual G {v}, residualDegree G {v} w) =
        2 * internalEdgeCount G (boundary G {v}) := by exact_mod_cast degreeSum
  change crossCount G (residual G {v}) (residual G {v}) = _ at naturalSum
  rw [crossCount_self] at naturalSum
  omega

/-- The triangle case at order `2d` is strictly below the coefficient of
`2(1+z)^d-1`. The same argument works already at size three. -/
theorem singleBlockTriangle_count_lt {d t : ℕ}
    (regular : G.IsRegularOfDegree d) (order : Fintype.card V = 2 * d)
    (atLeastThree : 3 ≤ t) (within : t ≤ d) (triangle : TriangleWitness G) :
    independentSetCount G t < 2 * d.choose t := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = k + 1 := ⟨t - 1, by omega⟩
  have eachBound (v : V) : extensionCount G {v} k ≤ (d - 1).choose k := by
    simpa only [residual_card_singleton_of_twice_degree G regular order v] using
      extensionCount_le_choose G {v} k
  obtain ⟨v, boundaryEdge⟩ := (triangleWitness_iff_boundary_singleton_edge G).mp triangle
  have missing : extensionCount G {v} k < (d - 1).choose k := by
    rw [← residual_card_singleton_of_twice_degree G regular order v]
    refine extensionCount_lt_choose_of_residualEdge G {v} (by omega) ?_ ?_
    · rw [residual_card_singleton_of_twice_degree G regular order v]
      omega
    · rwa [singleton_residual_edges_eq_boundary_of_twice_degree G regular order v]
  have marked :
      (k + 1) * independentSetCount G (k + 1) = ∑ w : V, extensionCount G {w} k := by
    simpa [independentSetCount] using marked_extension_count G ∅ k
  have chooseMark : d * (d - 1).choose k = (k + 1) * d.choose (k + 1) := by
    have dSucc : d - 1 + 1 = d := by omega
    simpa only [dSucc, Nat.mul_comm] using Nat.add_one_mul_choose_eq (d - 1) k
  apply Nat.lt_of_mul_lt_mul_left (a := k + 1)
  calc
    (k + 1) * independentSetCount G (k + 1) = ∑ w : V, extensionCount G {w} k := marked
    _ < ∑ _w : V, (d - 1).choose k :=
      Finset.sum_lt_sum (fun w _ => eachBound w) ⟨v, Finset.mem_univ _, missing⟩
    _ = (k + 1) * (2 * d.choose (k + 1)) := by
      simp only [Finset.sum_const, Finset.card_univ, order, nsmul_eq_mul]
      calc
        (2 * d) * (d - 1).choose k = 2 * (d * (d - 1).choose k) := by rw [Nat.mul_assoc]
        _ = _ := by rw [chooseMark]; ac_rfl

#print axioms extensionCount_lt_choose_of_residualEdge
#print axioms singleton_residual_edges_eq_boundary_of_twice_degree
#print axioms singleBlockTriangle_count_lt

end KiwiLean.R549
