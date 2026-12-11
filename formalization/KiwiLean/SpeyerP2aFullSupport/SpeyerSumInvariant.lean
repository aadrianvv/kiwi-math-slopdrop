module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerSumFactorization
public import KiwiLean.SpeyerP2aFullSupport.SpeyerF0DiagonalH

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid Polynomial
open scoped BigOperators Classical MonoidAlgebra Polynomial
variable {m n k : ℕ}

noncomputable def joinBasesEquiv (e : Fin (m+1) ⊕ Fin (n+1) ≃ Fin (k+1)) :
    Set (Fin (m+1)) × Set (Fin (n+1)) ≃ Set (Fin (k+1)) where
  toFun x := joinBases e x.1 x.2
  invFun D := (Sum.inl ⁻¹' (e ⁻¹' D), Sum.inr ⁻¹' (e ⁻¹' D))
  left_inv x := Prod.ext (joinBases_left e x.1 x.2) (joinBases_right e x.1 x.2)
  right_inv := joinBases_all e

theorem join_exteriorWeight (e : Fin (m+2) ⊕ Fin (n+2) ≃ Fin (k+2))
    (T : Fin (k+2) → ℝˣ) (u v : ℝ) (B : Set (Fin (m+2))) (C : Set (Fin (n+2))) :
    exteriorWeight T u v (joinBases e B C) =
      exteriorWeight (fun i => T (e (.inl i))) u v B *
      exteriorWeight (fun i => T (e (.inr i))) u v C := by
  unfold exteriorWeight
  rw [←Equiv.prod_comp e,Fintype.prod_sum_type]
  simp [joinBases]

theorem classicalF0_sum_factor (e : Fin (m+2) ⊕ Fin (n+2) ≃ Fin (k+2))
    (M : Matroid (Fin (m+2))) (N : Matroid (Fin (n+2))) (hM : M.E = univ) (hN : N.E = univ)
    (hS : ((M.sum N).mapEquiv e).E = univ)
    (T : Fin (k+2) → ℝˣ) (hT : Function.Injective T) (u v : ℝ) :
    let U : Fin (m+2) → ℝˣ := fun i => T (e (.inl i))
    let V : Fin (n+2) → ℝˣ := fun i => T (e (.inr i))
    let hU : Function.Injective U := hT.comp (e.injective.comp Sum.inl_injective)
    let hV : Function.Injective V := hT.comp (e.injective.comp Sum.inr_injective)
    classicalF0 T hT ((M.sum N).mapEquiv e) hS u v =
      classicalF0 U hU M hM u v * classicalF0 V hV N hN u v := by
  intro U V hU hV
  simp only [classicalF0, Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
  rw [←Equiv.sum_comp (joinBasesEquiv e),Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro B _
  apply Finset.sum_congr rfl
  intro D _
  change (if ((M.sum N).mapEquiv e).IsBase (joinBases e B D) then _ else _) = _
  rw [joinBases_isBase e M N]
  by_cases a : M.IsBase B <;> by_cases b : N.IsBase D <;> simp only [a,b,ite_true,ite_false,
    and_true,and_false,zero_mul,mul_zero]
  change basisHilbert (torusScalar T) (torusScalar_root_ne T hT) ((M.sum N).mapEquiv e) hS (joinBases e B D) * exteriorWeight T u v (joinBases e B D) = _
  rw [sumHilbert_factor e M N hM hN hS T hT a b,join_exteriorWeight]
  ring

#print axioms classicalF0_sum_factor

theorem classicalHPoly_sum_factor (e : Fin (m+2) ⊕ Fin (n+2) ≃ Fin (k+2))
    (M : Matroid (Fin (m+2))) (N : Matroid (Fin (n+2))) (hM : M.E = univ) (hN : N.E = univ)
    (hS : ((M.sum N).mapEquiv e).E = univ)
    (cM : ∀ i, ¬M.IsColoop i) (cN : ∀ i, ¬N.IsColoop i)
    (cS : ∀ i, ¬((M.sum N).mapEquiv e).IsColoop i)
    (T : Fin (k+2) → ℝˣ) (hT : Function.Injective T) :
    classicalHPoly ((M.sum N).mapEquiv e) (fun i => (T i : ℝ)) =
    classicalHPoly M (fun i => (T (e (.inl i)) : ℝ)) *
      classicalHPoly N (fun i => (T (e (.inr i)) : ℝ)) := by
  apply Polynomial.funext
  intro x
  rw [eval_mul, classicalHPoly_evaluate _ hS cS T hT]
  rw [classicalF0_sum_factor e M N hM hN hS T hT]
  rw [← classicalHPoly_evaluate M hM cM, ← classicalHPoly_evaluate N hN cN]

#print axioms classicalHPoly_sum_factor
end KiwiLean.Speyer.Structure
