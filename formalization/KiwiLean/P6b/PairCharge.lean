import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-! The finite charging inequality for the pair-volume bound.
An oriented edge i→j charges at most the reciprocal of the degree of j. -/
namespace KiwiLean.P6b
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Every edge at one or both endpoints is in the graph; the given edge
is the only one counted in both incidence sets. -/
theorem degree_pair_le_edges (G : SimpleGraph V) [DecidableRel G.Adj]
    {i j : V} (h : G.Adj i j) :
    G.degree i + G.degree j ≤ G.edgeFinset.card+1 := by
  classical
  let A := G.incidenceFinset i
  let B := G.incidenceFinset j
  have hc : A ∩ B ⊆ {s(i,j)} := by
    intro e
    induction e using Sym2.ind with
    | h a b =>
      intro he
      have H := Finset.mem_inter.mp he
      have hi : i ∈ s(a,b) := (G.mem_incidenceFinset.mp H.1).2
      have hj : j ∈ s(a,b) := (G.mem_incidenceFinset.mp H.2).2
      rw [Sym2.mem_iff] at hi hj
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
      · exact False.elim (h.ne rfl)
      · exact Finset.mem_singleton_self _
      · apply Finset.mem_singleton.mpr
        exact Sym2.eq_swap
      · exact False.elim (h.ne rfl)
  have he : (A ∪ B).card ≤ G.edgeFinset.card :=
    card_le_card (union_subset (G.incidenceFinset_subset i) (G.incidenceFinset_subset j))
  have hs : (A ∩ B).card ≤ 1 := (card_le_card hc).trans_eq (card_singleton _)
  have hw := card_union_add_card_inter A B
  rw [show A.card = G.degree i from G.card_incidenceFinset_eq_degree i,
    show B.card = G.degree j from G.card_incidenceFinset_eq_degree j] at hw
  omega

theorem pair_charge_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpos : ∀ i, 0 < G.degree i) :
    (∑ i, (1:ℝ)/((G.edgeFinset.card:ℝ)+1-G.degree i)) ≤
      (2*(Fintype.card V:ℝ))/((G.edgeFinset.card:ℝ)+1) := by
  classical
  let H : ℝ := G.edgeFinset.card + 1
  let d (i : V) : ℝ := G.degree i
  have hH : 0 < H := by unfold H; positivity
  have hd (i : V) : 0 < d i := by unfold d; exact_mod_cast hpos i
  have hden (i : V) : 0 < H-d i := by
    have hh : d i ≤ (G.edgeFinset.card:ℝ) := by unfold d; exact_mod_cast G.degree_le_card_edgeFinset i
    dsimp [H]
    linarith
  have hsum : (∑ i, d i / (H-d i)) ≤ Fintype.card V := by
    calc
      _ = ∑ i, ∑ j, if G.Adj i j then (H-d i)⁻¹ else 0 := by
        apply sum_congr rfl
        intro i _
        rw [← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
        simp only [d,SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
      _ ≤ ∑ i : V, ∑ j : V, if G.Adj i j then (d j)⁻¹ else 0 := by
        apply sum_le_sum
        intro i _
        apply sum_le_sum
        intro j _
        by_cases h : G.Adj i j
        · rw [ite_eq_left h,ite_eq_left h]
          have hp : d i + d j ≤ H := by
            dsimp [d,H]
            exact_mod_cast degree_pair_le_edges G h
          exact inv_anti₀ (hd j) (by linarith)
        · simp [h]
      _ = ∑ j : V, ∑ i : V, if G.Adj j i then (d j)⁻¹ else 0 := by
        rw [sum_comm]
        simp only [G.adj_comm]
      _ = _ := by
        have hconst (j : V) :
            (∑ i : V, if G.Adj j i then (d j)⁻¹ else 0) = 1 := by
          rw [← sum_filter,sum_const,nsmul_eq_mul]
          rw [← SimpleGraph.neighborFinset_eq_filter, ← SimpleGraph.degree]
          change d j * (d j)⁻¹ = 1
          exact mul_inv_cancel₀ (hd j).ne'
        simp only [hconst,sum_const,card_univ,nsmul_eq_mul,mul_one]
  change (∑ i, 1/(H-d i)) ≤ 2*(Fintype.card V:ℝ)/H
  rw [le_div_iff₀ hH, Finset.sum_mul]
  have He (i : V) : 1/(H-d i)*H = 1+d i/(H-d i) := by
    field_simp [(hden i).ne']
    ring
  simp only [He,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
  linarith only [hsum]

#print axioms degree_pair_le_edges
#print axioms pair_charge_bound
end
end KiwiLean.P6b
