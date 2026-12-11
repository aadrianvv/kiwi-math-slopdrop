import KiwiLean.ClumsyPacking.AuditA4TreeDirections

namespace KiwiLean.AuditA4
open SimpleGraph

variable {k N : ℕ} [NeZero N]

omit [NeZero N] in
theorem reduced_edge_step (C : Shape k) {B : SimpleGraph ↥C.cells}
    (hB : B≤cellGraph C.cells) (b : OrientedEdge B (treeRank C)) :
    edgeStep (treeLabel N C) b = reducePoint N east ∨
      edgeStep (treeLabel N C) b = reducePoint N north := by
  have E : edgeStep (treeLabel N C) b =
      reducePoint N (b.val.2.val-b.val.1.val) := (map_sub _ _ _).symm
  rw [E]
  exact (positive_unitStep (hB b.prop.1) b.prop.2).imp
    (congrArg (reducePoint N)) (congrArg (reducePoint N))

theorem self_bound_full_adj (C : Shape k) (hN : 2<(N:ℤ)) (hBox : 2*((k:ℤ)-1)<(N:ℤ)) :
    let S := shapeTree C
    let B := cellGraph C.cells
    let f := treeLabel N C
    let r := treeRank C
    directionCount S f r (reducePoint N east)*directionCount B f r (reducePoint N east) +
      directionCount S f r (reducePoint N north)*directionCount B f r (reducePoint N north) +
      (diff (reducedCells N C) (reducedCells N C)).card≤C.cells.card^2 := by
  have H := finite_forest_difference_le (shapeTree C) (cellGraph C.cells)
    (treeLabel N C) (treeLabel N C) (treeRank C) (treeRank C) (reducePoint N east)
    (reducePoint N north)
    (by intro a a' b b' ha hb he hr; exact synchronized_height hN (shapeTree_le C ha) hb he hr)
    (east_ne_north_reduced hN) (treeLabel_injective C hBox) (shapeTree_isTree C).isAcyclic
    (tree_edge_rank_ne C) (treeLabel_edge_step C)
  simpa only [tree_supportDiffs_eq,Fintype.card_coe,pow_two] using H

theorem adjacency_eq_tree_of_self_saturation (C : Shape k)
    (hN : 2<(N:ℤ)) (hBox : 2*((k:ℤ)-1)<(N:ℤ))
    (hSat : hCount C^2+vCount C^2+(diff (reducedCells N C) (reducedCells N C)).card=C.cells.card^2) :
    cellGraph C.cells=shapeTree C := by
  classical
  apply le_antisymm _ (shapeTree_le C)
  intro a b hab
  by_contra ht
  obtain ⟨e,he|he⟩ := oriented_edge_of_adj C le_rfl hab
  all_goals
    have Hnt : ¬(shapeTree C).Adj e.val.1 e.val.2 := by
      rw [he]
      exact fun ha => ht (by first | exact ha | exact ha.symm)
    have H := directionCount_strict (shapeTree_le C) (treeLabel N C) (treeRank C) e Hnt
    have Hbound := self_bound_full_adj C hN hBox
    dsimp only at Hbound
    have HE := directionCount_mono (shapeTree_le C) (treeLabel N C) (treeRank C) (reducePoint N east)
    have HN := directionCount_mono (shapeTree_le C) (treeLabel N C) (treeRank C) (reducePoint N north)
    have HR₁ := directionCount_reduce C hN (show unitStep east from Or.inl rfl)
    have HR₂ := directionCount_reduce C hN (show unitStep north from Or.inr (Or.inl rfl))
    change _ = hCount C at HR₁
    change _ = vCount C at HR₂
    rw [HR₁,HR₂] at Hbound
    rw [HR₁] at HE
    rw [HR₂] at HN
    rcases reduced_edge_step (N:=N) C le_rfl e with hE|hN'
    · rw [hE,HR₁] at H
      have hcoord : e.val.1.val.1≠e.val.2.val.1 := by
        have hI := eq_of_reduce_eq_inBox (N:=N) hN
          (unitStep_inBox (show unitStep (e.val.2.val-e.val.1.val) from e.prop.1))
          (unitStep_inBox (show unitStep east from Or.inl rfl))
          ((map_sub _ _ _).trans hE)
        have hP := congrArg Prod.fst hI
        change e.val.2.val.1-e.val.1.val.1=1 at hP
        omega
      have hp := hCount_pos_of_coord C hcoord
      have h₁ := Nat.mul_lt_mul_of_pos_left H hp
      have h₂ := Nat.mul_le_mul_left (vCount C) HN
      rw [pow_two,pow_two] at hSat
      omega
    · rw [hN',HR₂] at H
      have hcoord : e.val.1.val.2≠e.val.2.val.2 := by
        have hI := eq_of_reduce_eq_inBox (N:=N) hN
          (unitStep_inBox (show unitStep (e.val.2.val-e.val.1.val) from e.prop.1))
          (unitStep_inBox (show unitStep north from Or.inr (Or.inl rfl)))
          ((map_sub _ _ _).trans hN')
        have hP := congrArg Prod.snd hI
        change e.val.2.val.2-e.val.1.val.2=1 at hP
        omega
      have hp := vCount_pos_of_coord C hcoord
      have h₁ := Nat.mul_lt_mul_of_pos_left H hp
      have h₂ := Nat.mul_le_mul_left (hCount C) HE
      rw [pow_two,pow_two] at hSat
      omega

#print axioms adjacency_eq_tree_of_self_saturation
end KiwiLean.AuditA4
