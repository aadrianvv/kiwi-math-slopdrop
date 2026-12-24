module

public import KiwiLean.SpeyerP2bcSupport.GenericCutRegroup
public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedBlockDegrees

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure Matroid Polynomial Set
open scoped Classical BigOperators Polynomial

theorem blockQuotientPoly_eq_local {n : ℕ} (M : Matroid (Fin (n+1)))
    (s : FinOrder (n+1)) (x : RealZeroSum n) (hs : refinesPoint s x)
    (z : Fin (n+1) → ℝ) (k : levelsOf s x) :
    (∑ p, blockQuotientPolyTerm M s x hs z k p) =
      localQuotientPoly (canonicalBlock M s x hs k) (localBlockLabels s s x hs z k)
        (decide (k=levelAt s x (Fin.last n))) := rfl

theorem centeredCut_factorization {n : ℕ} (M : Matroid (Fin (n+2))) (hg : M.E=univ)
    (F : Set (Fin (n+2))) (hne : F.Nonempty) (hp : F ≠ univ)
    (s : FinOrder (n+2)) (hs : refinesPoint s (centeredCutPoint F))
    (z : Fin (n+2) → ℝ) (d : ℕ) :
    let x := centeredCutPoint F
    let a := levelAt s x 0
    let b := levelAt s x (Fin.last (n+1))
    (∑ t, if refinesPoint t x then
      (quotientPolyWeight (orderBasisFlag M t) (z ∘ t)).coeff d / tiedDen t x z else 0) =
    (localQuotientPoly (canonicalBlock M s x hs a) (localBlockLabels s s x hs z a) false *
      localQuotientPoly (canonicalBlock M s x hs b) (localBlockLabels s s x hs z b) true).coeff d := by
  intro x a b
  unfold quotientPolyWeight
  simp only [Function.comp_apply]
  rw [quotient_flag_coeff_factorization_at M hg s x hs z d,
    prod_levels_centeredCut F hne hp s hs,blockQuotientPoly_eq_local,blockQuotientPoly_eq_local]
  simp [a,b,x,centeredCut_level_ne F hne hp s hs]

#print axioms centeredCut_factorization
end KiwiLean.Speyer.Structure.Cells
