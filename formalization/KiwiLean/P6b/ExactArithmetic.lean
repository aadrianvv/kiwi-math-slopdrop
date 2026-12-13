import KiwiLean.P6b.ExactDefects
import KiwiLean.P6b.ColorFactor

/-! Natural-number forms of the edit count, and the degree bounds
needed for orientation. The cross count depends only on the part sizes. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a KiwiLean.P6b.Spread KiwiLean.P6b.Deletion Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V]

theorem internal_degree (G : SimpleGraph V) (c : V → I) (x : V) :
    (neighborsFor G c x (c x)).card ≤ internalCount G c := by
  have he : neighborsFor G c x (c x) = (insideGraph G c).neighborFinset x := by
    ext y
    simp only [mem_neighborsFor,SimpleGraph.mem_neighborFinset,insideGraph_adj]
    exact ⟨fun h ↦ ⟨h.2,h.1.symm⟩,fun h ↦ ⟨h.2.symm,h.1⟩⟩
  rw [he,SimpleGraph.card_neighborFinset_eq_degree]
  exact (insideGraph G c).degree_le_card_edgeFinset x

theorem missing_degree (G : SimpleGraph V) (c : V → I) (x : V) :
    (crossMiss G c x).card ≤ missingCount G c := by
  have he : crossMiss G c x = (missedGraph G c).neighborFinset x := by
    ext y
    simp only [mem_crossMiss,SimpleGraph.mem_neighborFinset,missedGraph_adj]
  rw [he,SimpleGraph.card_neighborFinset_eq_degree]
  exact (missedGraph G c).degree_le_card_edgeFinset x

theorem edge_sum (G : SimpleGraph V) [DecidableRel G.Adj] :
    2*G.edgeFinset.card + (orderedMiss G).card = (Fintype.card V)^2 := by
  rw [G.two_mul_card_edgeFinset,orderedMiss,card_filter_add_card_filter_not,card_univ,
    Fintype.card_prod,sq]

theorem density_edges (G : SimpleGraph V) [DecidableRel G.Adj] :
    2*(G.edgeFinset.card:ℝ)+(Fintype.card V:ℝ)^2 * density G = (Fintype.card V:ℝ)^2 := by
  rw [density_scaled]
  exact_mod_cast edge_sum G

variable [Fintype I]

def crossCount (m : I → ℕ) := ((∑ i, m i)^2 - ∑ i, (m i)^2)/2

theorem cross_balance (G : SimpleGraph V) (c : V → I) :
    G.edgeFinset.card + missingCount G c =
      crossCount (fun i ↦ (colorPart c i).card) + internalCount G c := by
  have hc : ∑ i, (colorPart c i).card^2 ≤ (Fintype.card V)^2 := by
    rw [same_pair_count]
    simpa only [Fintype.card_prod,sq] using
      card_le_univ (univ.filter (fun z : V × V ↦ c z.2 = c z.1))
  have hs := edge_sum G
  have hd := defect_count G c
  rw [crossCount,color_total c]
  omega

theorem cross_defects (G : SimpleGraph V) (c : V → I)
    (h : internalCount G c * missingCount G c = 0) :
    internalCount G c = G.edgeFinset.card - crossCount (fun i ↦ (colorPart c i).card) ∧
    missingCount G c = crossCount (fun i ↦ (colorPart c i).card) - G.edgeFinset.card := by
  have hb := cross_balance G c
  rcases Nat.mul_eq_zero.mp h with h'|h' <;> omega

#print axioms cross_balance
#print axioms cross_defects
#print axioms internal_degree
#print axioms missing_degree
end
end KiwiLean.P6b.Exact
