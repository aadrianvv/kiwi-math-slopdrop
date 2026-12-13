import KiwiLean.P6b.TriangleStrict

/-! Equality for the actual clique body requires a star when there is
at least one edge. The possible triangle in the pair bound is excluded. -/
namespace KiwiLean.P6b
open KiwiLean.P6a Finset Filter
open scoped Topology
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

open Classical in
theorem clique_le_pair (G : SimpleGraph V) :
    gridVolume G ≤ pairVolume G := by
  classical
  refine le_of_tendsto_of_tendsto' (gridVolume_limit G) (pairVolume_tendsto G) fun K ↦ ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc : grid G K ⊆ pairGrid G K := by
    intro x hx
    apply mem_pairGrid.mpr
    refine ⟨fun v ↦ ?_,fun v w hvw ↦ ?_⟩
    · simpa using mem_grid.mp hx ({v} : Finset V) (by simp)
    · have h := mem_grid.mp hx ({v,w} : Finset V) (by simpa using (fun _ : v ≠ w ↦ hvw))
      rwa [sum_insert (notMem_singleton.mpr hvw.ne),sum_singleton] at h
  exact_mod_cast card_le_card hc

open Classical in
theorem clique_volume_equality_star (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ∃ a b, G.Adj a b)
    (h : gridVolume G = 1 / ((G.edgeFinset.card:ℝ)+1)) :
    ∃ c, ∀ x y, G.Adj x y → x = c ∨ y = c := by
  classical
  have he : pairVolume G = 1 / ((G.edgeFinset.card:ℝ)+1) := by
    apply le_antisymm (pairVolume_bound G)
    rw [← h]
    exact clique_le_pair G
  rcases pairVolume_equality_shape G hG he with H|⟨a,b,c,hab,hbc,hca,hs⟩
  · exact H
  · exfalso
    let e : Fin 3 ↪ V :=
      ⟨![a,b,c],by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first
          | rfl
          | exact False.elim (hab.ne hij)
          | exact False.elim (hab.ne.symm hij)
          | exact False.elim (hbc.ne hij)
          | exact False.elim (hbc.ne.symm hij)
          | exact False.elim (hca.ne hij)
          | exact False.elim (hca.ne.symm hij)⟩
    have hl := clique_volume_le_of_triangle G e (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first
        | exact False.elim (hij rfl)
        | exact hab
        | exact hab.symm
        | exact hbc
        | exact hbc.symm
        | exact hca
        | exact hca.symm)
    have hcard : G.edgeFinset.card ≤ 3 := by
      have hh : G.edgeFinset ⊆ ({s(a,b),s(b,c),s(c,a)} : Finset (Sym2 V)) := by
        intro x
        induction x using Sym2.ind with
        | h u v =>
          intro hx
          have huv : G.Adj u v := G.mem_edgeFinset.mp hx
          obtain ⟨hu,hv⟩ := hs u v huv
          simp only [mem_insert,mem_singleton]
          rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl
          · exact False.elim (huv.ne rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr Sym2.eq_swap)
          · exact Or.inl Sym2.eq_swap
          · exact False.elim (huv.ne rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl Sym2.eq_swap)
          · exact False.elim (huv.ne rfl)
      refine (card_le_card hh).trans (card_insert_le _ _ |>.trans ?_)
      exact Nat.succ_le_succ (card_insert_le _ _ |>.trans (by simp))
    have hc : (G.edgeFinset.card:ℝ) ≤ 3 := by exact_mod_cast hcard
    rw [h] at hl
    have hge : (1:ℝ)/4 ≤ 1/((G.edgeFinset.card:ℝ)+1) := by
      exact one_div_le_one_div_of_le (by positivity) (show (G.edgeFinset.card:ℝ)+1 ≤ 4 by linarith)
    linarith only [hge,hl]

#print axioms clique_volume_equality_star
end
end KiwiLean.P6b
