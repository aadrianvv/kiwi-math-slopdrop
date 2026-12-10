module

public import KiwiLean.SpeyerP2aSupport.SpeyerActualQuadraticDifference
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

open scoped BigOperators
namespace KiwiLean.Speyer

abbrev FixedOrder (n : ℕ) := Equiv.Perm (Fin n)

/-- An order of all coordinates is an old order and the actual position
of coordinate zero. The permutation inverse moves the split from the
range of a permutation to its domain. -/
noncomputable def ordersByMark (n : ℕ) :
    Fin (n+2) × FixedOrder (n+1) ≃ FixedOrder (n+2) :=
  ((Equiv.prodCongr (Equiv.refl _) (Equiv.inv _)).trans
    (Equiv.Perm.decomposeFin' (n := n)).symm).trans (Equiv.inv _)

theorem ordersByMark_at {n : ℕ} (k : Fin (n+2)) (s : FixedOrder (n+1)) :
    ordersByMark n (k,s) k = 0 := by
  change (Equiv.Perm.decomposeFin'Symm k s.symm).symm k = 0
  exact Equiv.Perm.decomposeFin'Symm_symm_eq_zero k s.symm

theorem ordersByMark_old {n : ℕ} (k : Fin (n+2)) (s : FixedOrder (n+1))
    (i : Fin (n+1)) :
    ordersByMark n (k,s) (k.succAbove i) = (s i).succ := by
  change (Equiv.Perm.decomposeFin'Symm k s.symm).symm (k.succAbove i) = (s i).succ
  simpa only [s.symm_apply_apply] using
    Equiv.Perm.decomposeFin'Symm_symm_succAbove k s.symm (s i)

theorem ordersByMark_insertion {n : ℕ} {E : Type*} (f : Fin (n+2) → E)
    (k : Fin (n+2)) (s : FixedOrder (n+1)) :
    (fun i => f (ordersByMark n (k,s) i)) =
      @Fin.insertNth (n+1) (fun _ => E) k (f 0) (fun i => f (s i).succ) := by
  funext i
  induction i using Fin.succAboveCases k with
  | x => rw [ordersByMark_at,Fin.insertNth_apply_same]
  | p i => rw [ordersByMark_old,Fin.insertNth_apply_succAbove]

theorem ofFn_insertNth {n : ℕ} {E : Type*} (k : Fin (n+1)) (e : E) (x : Fin n → E) :
    List.ofFn (@Fin.insertNth n (fun _ => E) k e x) = (List.ofFn x).insertIdx k.val e := by
  have hk : k.val ≤ n := by omega
  apply List.ext_getElem
  · rw [List.length_insertIdx_of_le_length (by simpa using hk),List.length_ofFn,List.length_ofFn]
  · intro j hL hR
    rw [List.getElem_ofFn,List.getElem_insertIdx]
    have hJ : j < n+1 := by simpa using hL
    let i : Fin (n+1) := ⟨j,hJ⟩
    change @Fin.insertNth n (fun _ => E) k e x i = _
    by_cases h : j < k.val
    · rw [dite_eq_left h,List.getElem_ofFn]
      let t : Fin n := ⟨j,by omega⟩
      have ht : k.succAbove t = i := by
        apply Fin.ext
        exact (succAbove_position k t).trans (ite_eq_left h)
      rw [← ht,Fin.insertNth_apply_succAbove]
    · rw [dite_eq_right h]
      by_cases h₂ : j = k.val
      · rw [dite_eq_left h₂,show i = k from Fin.ext h₂,Fin.insertNth_apply_same]
      · rw [dite_eq_right h₂,List.getElem_ofFn]
        let t : Fin n := ⟨j-1,by omega⟩
        have ht : k.succAbove t = i := by
          apply Fin.ext
          rw [succAbove_position,ite_eq_right (by dsimp [t]; omega)]
          change j-1+1 = j
          omega
        rw [← ht,Fin.insertNth_apply_succAbove]

theorem sum_ordersByMark {n : ℕ} (F : FixedOrder (n+2) → ℝ) :
    (∑ s, F s) = ∑ σ : FixedOrder (n+1), ∑ k : Fin (n+2), F (ordersByMark n (k,σ)) := by
  rw [Finset.sum_comm, ← Fintype.sum_prod_type (fun ks : Fin (n+2) × FixedOrder (n+1) => F (ordersByMark n ks))]
  exact (Fintype.sum_equiv (ordersByMark n) _ _ (fun _ => rfl)).symm

#print axioms ordersByMark_insertion
#print axioms ofFn_insertNth
#print axioms sum_ordersByMark
end KiwiLean.Speyer
