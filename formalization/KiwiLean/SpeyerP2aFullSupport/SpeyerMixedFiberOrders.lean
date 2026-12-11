module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedFlagRegroup

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set
open scoped BigOperators Classical
variable {n : ℕ}

theorem refining_values_equal (s t : FinOrder (n+1)) (x : RealZeroSum n)
    (hs : refinesPoint s x) (ht : refinesPoint t x) :
    ∀ i, x.val (s i) = x.val (t i) := by
  let f (i : Fin (n+1)) := x.val (s i)
  let g (i : Fin (n+1)) := x.val (t i)
  have H : List.Perm (List.ofFn f) (List.ofFn g) :=
    (Equiv.Perm.ofFn_comp_perm s x.val).trans (Equiv.Perm.ofFn_comp_perm t x.val).symm
  have P₁ : (List.ofFn f).SortedGE :=
    List.sortedGE_iff_pairwise.mpr (List.pairwise_ofFn.mpr (fun _ _ h => hs h.le))
  have P₂ : (List.ofFn g).SortedGE :=
    List.sortedGE_iff_pairwise.mpr (List.pairwise_ofFn.mpr (fun _ _ h => ht h.le))
  have E := H.eq_of_sortedGE P₁ P₂
  intro i
  have K := congrArg (fun l : List ℝ => l[i.val]?) E
  simpa only [List.getElem?_ofFn,i.isLt,dite_eq_left,Option.some.injEq,f,g] using K

noncomputable def preserveFiberEquiv {A K : Type*} (f : A → K) :
    {s : Equiv.Perm A // ∀ i, f (s i)=f i} ≃ (∀ k : K, Equiv.Perm {i // f i=k}) where
  toFun s k := s.val.subtypePerm (fun i => by rw [s.property i])
  invFun p :=
    ⟨((Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight p)).trans (Equiv.sigmaFiberEquiv f),
       fun i => (p (f i) ⟨i,rfl⟩).property⟩
  left_inv s := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    rfl
  right_inv p := by
    funext k
    apply Equiv.ext
    rintro ⟨i,hi⟩
    subst k
    apply Subtype.ext
    rfl

#print axioms refining_values_equal
#print axioms preserveFiberEquiv
end KiwiLean.Speyer.Structure.Cells
