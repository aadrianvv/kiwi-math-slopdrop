import KiwiLean.ClumsyPacking.AuditA4FullAdjacency
import KiwiLean.ClumsyPacking.AuditA4SelfDefect

namespace KiwiLean.AuditA4
open SimpleGraph

variable {k N : ℕ} [NeZero N]

theorem shape_forest_difference_strict (A C : Shape k)
    (hN : 2<(N:ℤ)) (hBox : 2*((k:ℤ)-1)<(N:ℤ)) (z : Torus N)
    (hz : Nonempty (FiberPair (treeLabel N A) (treeLabel N C) z))
    (hD : ¬(syncGraph (shapeTree A) (shapeTree C) (treeLabel N A) (treeLabel N C) z).Connected) :
    hCount A*hCount C+vCount A*vCount C+(diff (reducedCells N A) (reducedCells N C)).card<
      A.cells.card*C.cells.card := by
  have H := finite_forest_difference_strict (shapeTree A) (shapeTree C) (treeLabel N A)
    (treeLabel N C) (treeRank A) (treeRank C) (reducePoint N east) (reducePoint N north)
    (by intro a a' b b'; exact shape_sync_rank A C hN) (east_ne_north_reduced hN)
    (treeLabel_injective C hBox) (shapeTree_isTree A).isAcyclic (tree_edge_rank_ne A)
    (treeLabel_edge_step A) z (mem_supportDiffs.mpr hz) hD
  simpa only [directionCount_reduce _ hN (show unitStep east from Or.inl rfl),
    directionCount_reduce _ hN (show unitStep north from Or.inr (Or.inl rfl)),
    tree_supportDiffs_eq,Fintype.card_coe,hCount,vCount] using H

theorem fiber_connected_of_self_saturation (C : Shape k)
    (hN : 2<(N:ℤ)) (hBox : 2*((k:ℤ)-1)<(N:ℤ))
    (hSat : hCount C^2+vCount C^2+(diff (reducedCells N C) (reducedCells N C)).card=C.cells.card^2)
    (z : Torus N) (hz : Nonempty (FiberPair (treeLabel N C) (treeLabel N C) z)) :
    (syncGraph (shapeTree C) (shapeTree C) (treeLabel N C) (treeLabel N C) z).Connected := by
  by_contra hD
  have H := shape_forest_difference_strict C C hN hBox z hz hD
  rw [pow_two,pow_two,pow_two] at hSat
  omega

theorem self_deficit_witness (C : Shape k) (hN : 2<(N:ℤ)) (hBox : 2*((k:ℤ)-1)<(N:ℤ))
    (hDef : hCount C^2+vCount C^2+(diff (reducedCells N C) (reducedCells N C)).card<C.cells.card^2) :
    ∃ z ∈ diff (reducedCells N C) (reducedCells N C), ∀ A : Shape k,
      z ∈ diff (reducedCells N A) (reducedCells N A) →
      hCount A*hCount C+vCount A*vCount C+(diff (reducedCells N A) (reducedCells N C)).card<
        A.cells.card*C.cells.card := by
  classical
  -- In each nonempty fiber, connectedness would make its forest bound an equality.
  suffices H : ∃ w : Torus N, Nonempty (FiberPair (treeLabel N C) (treeLabel N C) w) ∧
      ¬(syncGraph (shapeTree C) (shapeTree C) (treeLabel N C) (treeLabel N C) w).Connected by
    obtain ⟨w,hw,hD⟩ := H
    obtain ⟨c₀,c₁,_,hZ⟩ := selfDefect_forces_cross_disconnected
      (shapeTree C) (shapeTree_isTree C) (treeLabel N C) (treeLabel_injective C hBox) w hw hD
    refine ⟨treeLabel N C c₁-treeLabel N C c₀,?_,?_⟩
    · rw [←tree_supportDiffs_eq]
      exact mem_supportDiffs.mpr ⟨⟨(c₁,c₀),rfl⟩⟩
    · intro A hA
      rw [←tree_supportDiffs_eq] at hA
      obtain ⟨⟨⟨a₁,a₀⟩,ha⟩⟩ := mem_supportDiffs.mp hA
      change treeLabel N A a₁-treeLabel N A a₀=treeLabel N C c₁-treeLabel N C c₀ at ha
      obtain ⟨z,hz,hd⟩ := hZ (T:=↥A.cells) (shapeTree A) (shapeTree_isTree A) (treeLabel N A)
        (treeLabel_injective A hBox) a₀ a₁ ha
      exact shape_forest_difference_strict A C hN hBox z hz hd
  by_contra! h
  let f := treeLabel N C
  let S := shapeTree C
  have he (w : Torus N) :
      syncEdgeCount S S f f w + (if w∈supportDiffs f f then 1 else 0)=Fintype.card (FiberPair f f w) := by
    by_cases hw : Nonempty (FiberPair f f w)
    · have hTree : (syncGraph S S f f w).IsTree :=
        ⟨h w hw,syncGraph_acyclic_fst (treeLabel_injective C hBox) (shapeTree_isTree C).isAcyclic⟩
      rw [ite_eq_left (mem_supportDiffs.mpr hw),syncEdgeCount]
      exact by simpa only [←Nat.card_eq_fintype_card] using
        ((isTree_iff_connected_and_card (G:=syncGraph S S f f w)).mp hTree).2
    · have W := fiber_budget_at S S f f (treeLabel_injective C hBox) (shapeTree_isTree C).isAcyclic w
      let : IsEmpty (FiberPair f f w) := not_nonempty_iff.mp hw
      rw [Fintype.card_eq_zero] at W ⊢
      omega
  have HE : (∑ w : Torus N,syncEdgeCount S S f f w)+(supportDiffs f f).card=C.cells.card^2 := by
    calc
      _ = ∑ w : Torus N,(syncEdgeCount S S f f w+(if w∈supportDiffs f f then 1 else 0)) := by
        rw [Finset.sum_add_distrib]
        simp
      _ = ∑ w : Torus N,Fintype.card (FiberPair f f w) := Finset.sum_congr rfl (fun w _ => he w)
      _ = _ := by rw [fiber_card_sum,Fintype.card_coe,pow_two]
  have HS := syncEdgeCount_formula S S f f (treeRank C) (treeRank C) (reducePoint N east)
    (reducePoint N north) (by intro a a' b b'; exact shape_sync_rank C C hN)
    (east_ne_north_reduced hN) (tree_edge_rank_ne C) (treeLabel_edge_step C)
  rw [HS] at HE
  dsimp only [S,f] at HE
  apply (ne_of_lt hDef)
  simpa only [directionCount_reduce _ hN (show unitStep east from Or.inl rfl),
    directionCount_reduce _ hN (show unitStep north from Or.inr (Or.inl rfl)),
    tree_supportDiffs_eq,Fintype.card_coe,hCount,vCount,←pow_two] using HE

#print axioms self_deficit_witness
end KiwiLean.AuditA4
