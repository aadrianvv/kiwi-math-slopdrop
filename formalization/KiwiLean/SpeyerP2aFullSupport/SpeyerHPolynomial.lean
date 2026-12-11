module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerFinkSpeyerReplay
public import KiwiLean.SpeyerP2aFullSupport.SpeyerCoefficientArithmetic
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Matroid
open scoped BigOperators Classical Polynomial
variable {n : ℕ}

noncomputable def hFactor (T : ℝ) (b l : Bool) : ℝ[X] :=
  if b then Polynomial.X + Polynomial.C (T-1)
  else Polynomial.C ((1-T)*(if l then 1 else T))

noncomputable def hOrderPoly (M : Matroid (Fin (n+2))) (T : Fin (n+2) → ℝ)
    (s : FinOrder (n+2)) : ℝ[X] :=
  Polynomial.C ((MvPolynomial.eval T (pathDen s))⁻¹) *
    ∏ k, hFactor (T (s k)) (orderBasisFlag M s k) (decide (k.val=n+1))

noncomputable def classicalHPoly (M : Matroid (Fin (n+2))) (T : Fin (n+2) → ℝ) : ℝ[X] :=
  ∑ s, hOrderPoly M T s

theorem hFactor_eval (T x : ℝ) (b l : Bool) :
    (hFactor T b l).eval x = reducedFactor T (x-1) (-1) b l := by
  cases b <;> cases l <;> simp [hFactor,reducedFactor]
  all_goals ring_nf
  case false.false => simp

theorem classicalHPoly_evaluate (M : Matroid (Fin (n+2))) (hM : M.E = Set.univ)
    (hC : ∀ i, ¬M.IsColoop i) (T : Fin (n+2) → ℝˣ) (hT : Function.Injective T) (x : ℝ) :
    (classicalHPoly M (fun i => (T i : ℝ))).eval x = classicalF0 T hT M hM (x-1) (-1) := by
  rw [classicalF0_eq_chamber_sum M hM hC]
  simp only [classicalHPoly,Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro s _
  simp only [hOrderPoly,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_prod,hFactor_eval,
    chamberWeight,map_prod]
  have h (k : Fin (n+2)) (b l : Bool) :
      MvPolynomial.eval (fun i => (T i : ℝ))
        (reducedFactor (MvPolynomial.X (s k)) (MvPolynomial.C (x-1)) (MvPolynomial.C (-1)) b l) =
        reducedFactor (T (s k) : ℝ) (x-1) (-1) b l := by
    cases b <;> cases l <;> simp [reducedFactor]
  simp_rw [h]
  ring

theorem classicalHPoly_independent (M : Matroid (Fin (n+2))) (hM : M.E = Set.univ)
    (hN : ∀ i, M.IsNonloop i) (hC : ∀ i, ¬M.IsColoop i)
    (T U : Fin (n+2) → ℝˣ) (hT : Function.Injective T) (hU : Function.Injective U) :
    classicalHPoly M (fun i => (T i : ℝ)) = classicalHPoly M (fun i => (U i : ℝ)) := by
  apply Polynomial.funext
  intro x
  rw [classicalHPoly_evaluate M hM hC T hT,classicalHPoly_evaluate M hM hC U hU]
  exact classicalF0_coordinate_independence M hM hN hC T U hT hU _ _

theorem linCharacter_den (a : Fin (n+2) → ℝ) (h : ℝ) (s : FinOrder (n+2)) :
    MvPolynomial.eval (fun i => 1-h*a i) (pathDen s) =
      h^(n+1) * ∏ k : Fin (n+1), (a (s k.succ)-a (s k.castSucc)) := by
  rw [pathDen,map_prod]
  simp only [map_sub,MvPolynomial.eval_X]
  have H (k : Fin (n+1)) :
      1-h*a (s k.castSucc) - (1-h*a (s k.succ)) =
      h*(a (s k.succ)-a (s k.castSucc)) := by ring
  simp_rw [H,Finset.prod_mul_distrib]
  simp

#print axioms classicalHPoly_independent
end KiwiLean.Speyer.Structure
