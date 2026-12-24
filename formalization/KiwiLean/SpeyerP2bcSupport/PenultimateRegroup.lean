module

public import KiwiLean.SpeyerP2aFull
public import KiwiLean.SpeyerP2bcSupport.AllDegreeExtraction

@[expose] public section

namespace KiwiLean.Speyer.Penultimate
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Cells
open Matroid Polynomial
open scoped BigOperators Polynomial Classical

noncomputable def penultimateQWeight {n : ℕ} (M : Matroid (Fin (n+2))) (s : FinOrder (n+2))
    (z : Fin (n+2) → ℝ) : ℝ :=
  (∏ j ∈ orderQ M s, z (s j)) *
    (∏ j ∈ orderW M s, (1+C (-z (s j))*X)).coeff (M.eRank.toNat-2)

theorem basisFactor_eq_orderA {n : ℕ} (M : Matroid (Fin (n+2))) (s : FinOrder (n+2))
    (z : Fin (n+2) → ℝ) :
    basisFactor (orderBasisFlag M s) (z ∘ s) = ∏ j ∈ orderA M s, (1+C (-z (s j))*X) := by
  rw [basisFactor,orderA,Finset.prod_filter]
  rfl

/-- Exact, signed two-fan regrouping of the coefficient at rank minus one in the
rank orientation. No positivity of the quotient-side factor is assumed. -/
theorem penultimate_exact_regroup {n : ℕ} (M : Matroid (Fin (n+2))) (hG : M.E = Set.univ)
    (hM : CircuitConnected M) (hr : 2 ≤ M.eRank.toNat)
    (z : Fin (n+2) → ℝ) (hz : Function.Injective z) :
    ∃ d : RealZeroSum (n+1),
      (∀ s t : FinOrder (n+2), ∀ x : RealZeroSum (n+1),
        Disjoint (tiedSpan (orderRow s) (tiedIndices (orderRow s) x))
          (tiedSpan (orderRow t) (tiedIndices (orderRow t) (x-d)))) ∧
      (actualG M).coeff (M.eRank.toNat-1) =
        (-1 : ℝ)^M.eRank.toNat * ∑ x ∈ allPairPoints d,
          (∑ s, if refinesPoint s x then penultimateQWeight M s z / tiedDen s x z else 0) *
          (∑ t, if refinesPoint t (x-d) then
            (basisFactor (orderBasisFlag M t) (z ∘ t)).coeff 1 / tiedDen t (x-d) z else 0) := by
  have hid : Set.range (id : Fin (n+2) → Fin (n+2)) = M.E := by rw [Set.range_id,hG]
  have H := actualG_coeff_positive_degree_connected M hM id Function.injective_id hid
    (i := M.eRank.toNat-1) (by omega) (by omega) z hz
  rw [Matroid.comap_id,show 1+(M.eRank.toNat-1) = M.eRank.toNat by omega] at H
  obtain ⟨d,hd,hs⟩ := mixed_flag_regroup z hz (fun s => penultimateQWeight M s z)
    (fun s => (basisFactor (orderBasisFlag M s) (z ∘ s)).coeff 1)
  refine ⟨d,hd,?_⟩
  rw [H,← hs]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [basisFactor_eq_orderA,penultimateQWeight,orderDegreeWeight,orderD,orderA_card M hG s]
  rw [show M.eRank.toNat - (M.eRank.toNat-1) = 1 by omega,
    show M.eRank.toNat-1-1 = M.eRank.toNat-2 by omega]
  ring

/-- The basis-side linear contribution can only come from cones with at most
one tied edge. This is the degree constraint behind the ray reduction. -/
theorem penultimate_basis_support {n : ℕ} (M : Matroid (Fin (n+1))) (hG : M.E = Set.univ)
    (s : FinOrder (n+1)) (x : RealZeroSum n) (hs : refinesPoint s x)
    (z : Fin (n+1) → ℝ) (hz : Function.Injective z)
    (hdeg : 1 < ∑ k : levelsOf s x, fiberSpan s x k) :
    (∑ t, if refinesPoint t x then
      (basisFactor (orderBasisFlag M t) (z ∘ t)).coeff 1 / tiedDen t x z else 0) = 0 := by
  rw [basis_flag_coeff_factorization M hG s x hs z]
  have h (k : levelsOf s x) := localBWeight_trailing (canonicalBlock M s x hs k)
    (canonicalBlock_ground M s x hs k) (localBlockLabels s s x hs z k)
    (hz.comp (blockEnumeration_injective s s x hs k))
  choose q _ hq using h
  have E : (∏ k : levelsOf s x, localBWeight (canonicalBlock M s x hs k) (localBlockLabels s s x hs z k)) =
    X^(∑ k : levelsOf s x, fiberSpan s x k) * ∏ k, q k := by
    simp only [hq,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  rw [E,mul_comm (X^_) _,coeff_mul_X_pow',ite_eq_right (not_le_of_gt hdeg)]

#print axioms penultimate_basis_support
#print axioms penultimate_exact_regroup
end KiwiLean.Speyer.Penultimate
