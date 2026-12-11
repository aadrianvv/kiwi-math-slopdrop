module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotZeroSums

@[expose] public section

namespace KiwiLean.Speyer.Structure
open scoped BigOperators
variable {R : Type*} [AddCommGroup R] {m n : ℕ}

def pivotBlockChart (p : Fin (n+1)) : ZeroSumVec n R ≃+ blockZero (Fin n) R where
  toFun x := ⟨(fun i => x.val (p.succAbove i),x.val p),by
    have H : ∑ i,x.val i=0 := x.property
    rw [Fin.sum_univ_succAbove _ p,add_comm] at H
    exact H⟩
  invFun v := ⟨Fin.insertNth p v.val.2 v.val.1,by
    change ∑ i, Fin.insertNth p v.val.2 v.val.1 i=0
    rw [Fin.sum_univ_succAbove _ p, Fin.insertNth_apply_same]
    simp_rw [Fin.insertNth_apply_succAbove]
    exact (add_comm _ _).trans v.property⟩
  left_inv x := by
    apply Subtype.ext; funext i
    change @Fin.insertNth n (fun _ => R) p (x.val p) (fun j => x.val (p.succAbove j)) i = x.val i
    rcases eq_or_ne i p with rfl | hi
    · exact Fin.insertNth_apply_same _ _ _
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
      exact Fin.insertNth_apply_succAbove _ _ _ _
  right_inv v := by
    apply Subtype.ext; apply Prod.ext
    · funext i
      change @Fin.insertNth n (fun _ => R) p v.val.2 v.val.1 (p.succAbove i) = v.val.1 i
      exact Fin.insertNth_apply_succAbove _ _ _ _
    · change @Fin.insertNth n (fun _ => R) p v.val.2 v.val.1 p = v.val.2
      exact Fin.insertNth_apply_same _ _ _
  map_add' x y := by
    apply Subtype.ext
    rfl

def mergeBlockChart : mergedZero (Fin m) (Fin n) R ≃+ blockZero (Fin (m+n)) R where
  toFun x := ⟨(Sum.elim x.val.1 x.val.2.1 ∘ finSumFinEquiv.symm,x.val.2.2),by
    change (∑ i, Sum.elim x.val.1 x.val.2.1 (finSumFinEquiv.symm i))+x.val.2.2=0
    rw [Equiv.sum_comp,Fintype.sum_sum_type]
    exact x.property⟩
  invFun y := ⟨(fun i => y.val.1 (finSumFinEquiv (.inl i)),
      fun j => y.val.1 (finSumFinEquiv (.inr j)), y.val.2),by
    change (∑ i, y.val.1 (finSumFinEquiv (.inl i)))+(∑ j, y.val.1 (finSumFinEquiv (.inr j)))+
      y.val.2=0
    have H := Fintype.sum_sum_type (fun j : Fin m ⊕ Fin n => y.val.1 (finSumFinEquiv j))
    rw [←H,Equiv.sum_comp]
    exact y.property⟩
  left_inv x := by
    apply Subtype.ext; apply Prod.ext
    · funext i
      change Sum.elim x.val.1 x.val.2.1 (finSumFinEquiv.symm (finSumFinEquiv (.inl i))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    · apply Prod.ext
      · funext i
        change Sum.elim x.val.1 x.val.2.1 (finSumFinEquiv.symm (finSumFinEquiv (.inr i))) = _
        rw [Equiv.symm_apply_apply]
        rfl
      · rfl
  right_inv y := by
    apply Subtype.ext; apply Prod.ext
    · funext i
      obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m+n)).surjective i
      change Sum.elim (fun x => y.val.1 (finSumFinEquiv (.inl x))) (fun x => y.val.1 (finSumFinEquiv (.inr x)))
        (finSumFinEquiv.symm (finSumFinEquiv j)) = _
      rw [Equiv.symm_apply_apply]
      cases j <;> rfl
    · rfl
  map_add' x y := by
    apply Subtype.ext; apply Prod.ext
    · funext i
      change Sum.elim (fun j => x.val.1 j+y.val.1 j) (fun j => x.val.2.1 j+y.val.2.1 j)
        (finSumFinEquiv.symm i) = Sum.elim x.val.1 x.val.2.1 (finSumFinEquiv.symm i)+
          Sum.elim y.val.1 y.val.2.1 (finSumFinEquiv.symm i)
      cases finSumFinEquiv.symm i <;> rfl
    · rfl

def mergePivotChart (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1)) :
    ZeroSumVec m R × ZeroSumVec n R ≃+ ZeroSumVec (m+n) R :=
  ((pivotBlockChart p).prodCongr (pivotBlockChart q)).trans
    (zeroPivotMerge.trans (mergeBlockChart.trans (pivotBlockChart r).symm))

#print axioms mergePivotChart
end KiwiLean.Speyer.Structure
