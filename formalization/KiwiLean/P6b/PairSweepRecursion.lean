import KiwiLean.P6b.PairSweepCount

/-! A finite recursive bound for the pair-order polytope mesh. -/
namespace KiwiLean.P6b
open KiwiLean.P6a Finset Filter
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

open Classical in
private def pairCase (G : SimpleGraph V) (K : ℕ) (i : V) (r : ℕ) :
    Finset (V → ℕ) :=
  (pairGrid G K).filter (fun x ↦ edgeRadius K (x i) = r ∧
    ∀ j ≠ i, edgeRadius K (x i) < edgeRadius K (x j))

private theorem card_pairCase (G : SimpleGraph V) (K : ℕ) (i : V) (r : ℕ)
    (hi : ∃ j, G.Adj i j) :
    (pairCase G K i r).card ≤ (pairGrid (dropVertex G i) (K-2*r)).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun x (j : Remaining i) ↦ x j.val-r)
  · intro x hx
    obtain ⟨h0,hr,hu⟩ := mem_filter.mp hx
    have H := extremal_delete_feasible G (mem_pairGrid.mp h0) (fun j hj ↦ (hu j hj).le)
    rw [hr] at H
    exact mem_pairGrid.mpr H
  · intro x hx y hy he
    obtain ⟨hx0,rx,hxu⟩ := mem_filter.mp hx
    obtain ⟨hy0,ry,hyu⟩ := mem_filter.mp hy
    refine extremal_recover (mem_pairGrid.mp hx0) (mem_pairGrid.mp hy0) hi hxu hyu
      (rx.trans ry.symm) (fun j hj ↦ ?_)
    rw [rx,ry]
    exact congrFun he (⟨j,hj⟩ : Remaining i)

/-- The leading term comes from an isolated minimum radius, not from tied
or boundary configurations. Each fiber is controlled by one smaller graph. -/
theorem pairGrid_recursion (G : SimpleGraph V) (K : ℕ)
    (hV : Nonempty V) (hG : ∀ i, ∃ j, G.Adj i j) :
    (pairGrid G K).card ≤
      2 * (Fintype.card V)^2 * (K+1)^(Fintype.card V-1) +
        ∑ i : V, ∑ r ∈ range (K/2+1), (pairGrid (dropVertex G i) (K-2*r)).card := by
  classical
  let T := (pairGrid G K).filter
    (fun x ↦ ∃ i j : V, i ≠ j ∧ edgeRadius K (x i) = edgeRadius K (x j))
  let C (i : V) := (range (K/2+1)).biUnion (pairCase G K i)
  have hc : pairGrid G K ⊆ T ∪ univ.biUnion C := by
    intro x hx
    by_cases h : ∃ i j : V, i ≠ j ∧ edgeRadius K (x i) = edgeRadius K (x j)
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    · apply mem_union_right
      obtain ⟨i,hi,hmin⟩ := exists_min_image (univ : Finset V)
        (fun i ↦ edgeRadius K (x i)) (by
          obtain ⟨i⟩ := hV
          exact ⟨i,mem_univ i⟩)
      set r := edgeRadius K (x i)
      have hr : r ≤ K/2 := by
        have hK := (mem_pairGrid.mp hx).1 i
        have h₁ : r ≤ x i := min_le_left _ _
        have h₂ : r ≤ K-x i := min_le_right _ _
        omega
      refine mem_biUnion.mpr ⟨i,hi, mem_biUnion.mpr ⟨r, mem_range.mpr (by omega), ?_⟩⟩
      refine mem_filter.mpr ⟨hx,rfl,fun j hj ↦ lt_of_le_of_ne (hmin j (mem_univ _)) ?_⟩
      exact fun he ↦ h ⟨i,j,hj.symm,he⟩
  have ht : T.card ≤ 2*(Fintype.card V)^2*(K+1)^(Fintype.card V-1) :=
    pairGrid_tied_bound G K
  have hC : (univ.biUnion C).card ≤
      ∑ i : V, ∑ r ∈ range (K/2+1), (pairGrid (dropVertex G i) (K-2*r)).card := by
    refine card_biUnion_le.trans (sum_le_sum (fun i _ ↦ ?_))
    exact card_biUnion_le.trans (sum_le_sum (fun r _ ↦ card_pairCase G K i r (hG i)))
  exact (card_le_card hc).trans ((card_union_le T (univ.biUnion C)).trans (add_le_add ht hC))

#print axioms pairGrid_recursion
end
end KiwiLean.P6b
