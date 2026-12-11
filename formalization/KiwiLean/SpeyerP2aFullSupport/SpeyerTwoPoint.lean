module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerConstant

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Polynomial
open scoped BigOperators Polynomial Classical

theorem two_orders :
    (Finset.univ : Finset (FinOrder 2)) = {Equiv.refl _, Equiv.swap 0 1} := by
  ext s
  simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
  generalize h : s 0 = y
  fin_cases y
  · left
    apply Equiv.ext
    intro x
    fin_cases x
    · exact h
    · have h1 : s 1 ≠ 0 := fun he => (show (0:Fin 2) ≠ 1 by decide) (s.injective (h.trans he.symm))
      generalize h' : s 1 = y
      fin_cases y
      · exact False.elim (h1 h')
      · exact h'
  · right
    apply Equiv.ext
    intro x
    fin_cases x
    · simpa using h
    · have h1 : s 1 ≠ 1 := fun he => (show (0:Fin 2) ≠ 1 by decide) (s.injective (h.trans he.symm))
      generalize h' : s 1 = y
      fin_cases y
      · simpa using h'
      · exact False.elim (h1 h')

theorem two_point_HPoly (M : Matroid (Fin 2)) (hM : M.E = Set.univ)
    (hN : ∀ i, M.IsNonloop i) (hC : ∀ i, ¬M.IsColoop i)
    (T : Fin 2 → ℝˣ) (hT : Function.Injective T) :
    classicalHPoly M (fun i => (T i : ℝ)) = X := by
  apply Polynomial.funext
  intro x
  rw [classicalHPoly,eval_finsetSum]
  let a := (T 0 : ℝ)
  let b := (T 1 : ℝ)
  have ab : a≠b := fun H => (show (0:Fin 2)≠1 by decide) (hT (Units.ext H))
  rw [two_orders,Finset.sum_insert,Finset.sum_singleton]
  · have C (s : FinOrder 2) :
        (hOrderPoly M (fun i => (T i : ℝ)) s).eval x =
        (((T (s 0) : ℝ)+x-1)*(1-(T (s 1) : ℝ)))/((T (s 0):ℝ)-(T (s 1):ℝ)) := by
      rw [hOrderPoly,eval_mul,eval_C,eval_prod,Fin.prod_univ_two]
      rw [orderBasisFlag_first M s hN]
      have h : orderBasisFlag M s 1 = false := orderBasisFlag_last M s hM hC
      rw [h]
      have D : MvPolynomial.eval (fun i => (T i : ℝ)) (pathDen s) =
          (T (s 0):ℝ)-(T (s 1):ℝ) := by
        change MvPolynomial.eval _ (∏ k : Fin 1,
          (MvPolynomial.X (s k.castSucc)-MvPolynomial.X (s k.succ))) = _
        rw [map_prod,Fin.prod_univ_one]
        simp only [map_sub,MvPolynomial.eval_X]
        rfl
      rw [D]
      norm_num [hFactor,div_eq_mul_inv]
      ring
    rw [C,C,eval_X]
    have s01 : (Equiv.swap (0 : Fin 2) 1) 0 = 1 := by simp
    have s10 : (Equiv.swap (0 : Fin 2) 1) 1 = 0 := by simp
    simp only [Equiv.refl_apply,s01,s10]
    change ((a+x-1)*(1-b))/(a-b)+((b+x-1)*(1-a))/(b-a)=x
    field_simp [sub_ne_zero.mpr ab, sub_ne_zero.mpr ab.symm]
    ring
  · simp only [Finset.mem_singleton]
    intro H
    have E := congrArg (fun s : FinOrder 2 => s 0) H
    simp at E

#print axioms two_point_HPoly
end KiwiLean.Speyer.Structure
