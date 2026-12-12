module

public import KiwiLean.SpeyerP2bcSupport.P2bCutPrefix

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure Matroid Polynomial Set
open scoped BigOperators Classical Polynomial

theorem regroup_generic_deleted_edge_weights {n : ℕ} (W : FinOrder (n+2) → ℝ)
    (D : Set (Fin (n+2)) → ℝ) (z : Fin (n+2) → ℝ) :
    (∑ s, ∑ i : Fin (n+1), (W s / deletedEdgeDen z s i) * D (orderPrefixSet s (i.val+1))) =
      ∑ F : Set (Fin (n+2)), if F.Nonempty ∧ F ≠ univ then
        (∑ s, if refinesPoint s (centeredCutPoint F) then W s / tiedDen s (centeredCutPoint F) z else 0)*D F
        else 0 := by
  let X (s : FinOrder (n+2)) (i : Fin (n+1)) := orderPrefixSet s (i.val+1)
  let A (s : FinOrder (n+2)) (i : Fin (n+1)) := W s / deletedEdgeDen z s i
  change (∑ s, ∑ i, A s i * D (X s i)) = _
  have split_sum (s : FinOrder (n+2)) (i : Fin (n+1)) :
      A s i * D (X s i) = ∑ F : Set (Fin (n+2)), if X s i=F then A s i*D F else 0 := by
    rw [Finset.sum_eq_single_of_mem (X s i) (Finset.mem_univ _)]
    · simp
    · intro F _ h
      simp [Ne.symm h]
  simp_rw [split_sum]
  have swap : (∑ s, ∑ i, ∑ F : Set (Fin (n+2)), if X s i=F then A s i*D F else 0) =
      ∑ F : Set (Fin (n+2)), ∑ s, ∑ i, if X s i=F then A s i*D F else 0 := by
    calc
      _ = ∑ s, ∑ F : Set (Fin (n+2)), ∑ i, if X s i=F then A s i*D F else 0 := by
        exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [swap]
  apply Finset.sum_congr rfl
  intro F _
  by_cases hp : F.Nonempty ∧ F ≠ univ
  · rw [ite_eq_left hp,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : refinesPoint s (centeredCutPoint F)
    · obtain ⟨i,hi⟩ := cut_prefix_exists_of_refines s F hp.1 hp.2 h
      change X s i=F at hi
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),ite_eq_left hi,ite_eq_left h]
      · congr 1
        rw [←hi]
        exact congrArg (fun y => W s / y) (tiedDen_centeredCut_prefix s i z).symm
      · intro j _ hj
        have hn : X s j ≠ F := fun he => hj (prefix_cut_unique s j i (he.trans hi.symm))
        simp [hn]
    · rw [ite_eq_right h,zero_mul]
      apply Finset.sum_eq_zero
      intro i _
      have hn : X s i ≠ F := fun he => h (he ▸ refines_centeredCut_prefix s (i.val+1))
      simp [hn]
  · rw [ite_eq_right hp]
    apply Finset.sum_eq_zero
    intro s _
    apply Finset.sum_eq_zero
    intro i _
    have hn : X s i ≠ F := fun he => hp (he ▸ orderPrefix_nonempty_proper s i)
    simp [hn]


#print axioms regroup_generic_deleted_edge_weights
end KiwiLean.Speyer.Structure.Cells
