module

public import KiwiLean.SpeyerP2bcSupport.P2bBlockQuotient
public import KiwiLean.SpeyerP2bcSupport.P2bCutRegroup
public import KiwiLean.SpeyerP2bcSupport.FreeOneOrder

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure Matroid Polynomial Set
open scoped BigOperators Classical Polynomial

theorem quotient_flag_coeff_factorization_at {n : ℕ} (M : Matroid (Fin (n+2))) (hG : M.E=Set.univ)
    (s : FinOrder (n+2)) (x : RealZeroSum (n+1)) (hs : refinesPoint s x) (z : Fin (n+2) → ℝ) (d : ℕ) :
    (∑ t, if refinesPoint t x then
      (∏ j, poly_quotientFactor (z (t j)) (orderBasisFlag M t j) (decide (j.val=n+1))).coeff d /
        tiedDen t x z else 0) =
    (∏ k, ∑ p, blockQuotientPolyTerm M s x hs z k p).coeff d := by
  rw [←quotient_flag_poly_factorization M hG s x hs z,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : refinesPoint t x
  · rw [ite_eq_left h,ite_eq_left h,coeff_C_mul,div_eq_mul_inv,mul_comm]
    rfl
  · simp [h]

#print axioms quotient_flag_coeff_factorization_at
end KiwiLean.Speyer.Structure.Cells
