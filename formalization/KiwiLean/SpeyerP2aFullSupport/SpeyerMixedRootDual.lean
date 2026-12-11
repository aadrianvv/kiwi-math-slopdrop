module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedIntegerDual
public import KiwiLean.SpeyerP2aFullSupport.SpeyerChartLattice

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set
open scoped BigOperators Classical
variable {J : Type*} [Fintype J] {n : ℕ}

noncomputable def integralTail : ZeroSumVec n ℤ ≃+ (Fin n → ℤ) where
  toFun x i := x.val i.succ
  invFun u := ⟨@Fin.cases n (fun _ => ℤ) (-(∑ i, u i)) u, by
    change (∑ i : Fin (n+1), @Fin.cases n (fun _ => ℤ) (-(∑ i, u i)) u i) = 0
    rw [Fin.sum_univ_succ]
    simp⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    refine Fin.cases ?_ (fun _ => rfl) j
    have H := x.property
    change ∑ i, x.val i = 0 at H
    rw [Fin.sum_univ_succ] at H
    change -(∑ i : Fin n, x.val i.succ) = x.val 0
    omega
  right_inv _ := rfl
  map_add' _ _ := rfl

noncomputable def rootDualChart (l r : J → Fin (n+1)) (h : Function.Bijective (integerRows l r)) :
    AxisGroup J ≃* RootLattice n :=
  AddEquiv.toMultiplicative ((rowsDual l r h).toAddEquiv.trans integralTail.symm)

theorem rowDual_generator (l r : J → Fin (n+1)) (h : Function.Bijective (integerRows l r)) (j : J) :
    letI : DecidableEq J := Classical.decEq J
    rootDualChart l r h (axisGen j) = latticeRoot (r j) (l j) := by
  classical
  apply Multiplicative.toAdd.injective
  apply (integralTail (n:=n)).injective
  funext k
  change integralTail (integralTail.symm (rowsDual l r h (Pi.single j 1))) k =
    integralTail (rootVector (r j) (l j)) k
  rw [integralTail.apply_symm_apply]
  have H := rowsDual_dot l r h (Pi.single j 1) (Pi.single k 1)
  simp only [Pi.single_apply,ite_mul,mul_ite,mul_one,mul_zero,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at H
  rw [H]
  change anchor (Pi.single k 1) (l j) - anchor (Pi.single k 1) (r j) =
    Pi.single (M:=fun _ => ℤ) (l j) 1 k.succ - Pi.single (M:=fun _ => ℤ) (r j) 1 k.succ
  have E (i : Fin (n+1)) : anchor (Pi.single (M:=fun _ => ℤ) k (1:ℤ)) i = Pi.single (M:=fun _ => ℤ) i 1 k.succ := by
    refine Fin.cases (by simp [anchor]) (fun u => ?_) i
    simp [anchor,Pi.single_apply,eq_comm]
  rw [E,E]

#print axioms rowDual_generator
end KiwiLean.Speyer.Structure.Cells
