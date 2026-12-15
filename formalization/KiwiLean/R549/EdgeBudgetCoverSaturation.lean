import KiwiLean.R549.EdgeBudgetGraph
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# R549 edge-budget companion: the exact vertex-cover equality case

At the cover endpoint, the cover budget is saturated: every one of
its vertices has degree `d` and every edge is paid for exactly once.
Consequently the cover itself is independent, its complement is
independent, and no isolated vertex can belong to the cover.
-/

set_option autoImplicit false

open scoped BigOperators
open Finset

namespace KiwiLean.R549

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- An endpoint cover has exactly the required edges, only maximal-degree
vertices, and no internal edges. These conditions follow purely from
cover incidence, independently of any coefficient estimate. -/
theorem edgeBudget_cover_saturated (A : Finset V) {d a : ℕ} (hypotheses : EdgeBudgetHypotheses G d a)
    (cover : G.IsVertexCover (A : Set V)) (size : A.card = a) :
    G.edgeFinset.card = d * a ∧ (∀ v ∈ A, G.degree v = d) ∧ G.IsIndepSet (A : Set V) := by
  have bound : ∀ v ∈ A, G.degree v ≤ d := fun v _ => hypotheses.degree_le G v
  have incidence := Finset.sum_le_sum bound
  have const : (∑ _v ∈ A, d) = d * a := by simp [Nat.mul_comm, size]
  have edges : G.edgeFinset.card = d * a :=
    le_antisymm ((edgeCount_le_degreeSum_of_cover G A cover).trans (incidence.trans_eq const))
      hypotheses.edgeLowerBound
  have paid : (∑ v ∈ A, G.degree v) = ∑ _v ∈ A, d :=
    le_antisymm incidence (const.trans edges.symm ▸ (edgeCount_le_degreeSum_of_cover G A cover))
  have every := (Finset.sum_eq_sum_iff_of_le bound).mp paid
  have complement : ((univ \ A : Finset V) : Set V) = (A : Set V)ᶜ := by ext; simp
  have compIndependent : G.IsIndepSet ((univ \ A : Finset V) : Set V) := by
    rw [complement]
    exact SimpleGraph.isIndepSet_compl_iff_isVertexCover.mpr cover
  have ledger := edgeCount_add_internal_eq_degreeSum_add_complement G A
  rw [internalEdgeCount_zero_of_independent G compIndependent, add_zero, paid, const, edges] at ledger
  have noInside : internalEdgeCount G A = 0 := by omega
  refine ⟨edges, every, (independent_iff_noAdj G).mpr ?_⟩
  intro u hu v hv edge
  have edgeInside : 0 < internalEdgeCount G A := by
    rw [internalEdgeCount, Finset.card_pos, SimpleGraph.edgeFinset_nonempty,
      SimpleGraph.ne_bot_iff_exists_adj]
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩, edge⟩
  omega

/-- An independent endpoint set gives the actual bipartition from its
complementary minimum-budget cover. The cover lies in the support. -/
theorem edgeBudget_endpoint_bipartition (S : Finset V) {d a : ℕ}
    (hypotheses : EdgeBudgetHypotheses G d a) (independent : G.IsIndepSet (S : Set V))
    (size : S.card + a = Fintype.card V) :
    G.edgeFinset.card = d * a ∧
    G.IsBipartiteWith (S : Set V) (S : Set V)ᶜ ∧
    (∀ v ∉ S, G.degree v = d) ∧ {v | v ∉ S} ⊆ G.support := by
  let A := univ \ S
  have complement : (A : Set V) = (S : Set V)ᶜ := by ext; simp [A]
  have cover : G.IsVertexCover (A : Set V) := by
    rw [complement]
    exact SimpleGraph.isVertexCover_compl.mpr independent
  have card : A.card = a := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
    omega
  obtain ⟨edges, coverDegree, coverIndependent⟩ :=
    edgeBudget_cover_saturated G A hypotheses cover card
  have atDegree : ∀ v ∉ S, G.degree v = d :=
    fun v hv => coverDegree v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩)
  have noCross := (independent_iff_noAdj G).mp independent
  have coverNoCross := (independent_iff_noAdj G).mp coverIndependent
  refine ⟨edges, ⟨Set.disjoint_left.mpr (fun _ h h' => h' h), ?_⟩, atDegree, ?_⟩
  · intro u v edge
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · exact (noCross u hu v hv edge).elim
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
    · exact (coverNoCross u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩) v
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩) edge).elim
  · intro v hv
    exact (G.degree_pos_iff_mem_support v).mp (by rw [atDegree v hv]; exact hypotheses.degreePositive)

#print axioms edgeBudget_cover_saturated
#print axioms edgeBudget_endpoint_bipartition

end KiwiLean.R549
