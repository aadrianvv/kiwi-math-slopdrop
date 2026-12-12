module

public import KiwiLean.SpeyerP2bcSupport.AllDegreeExtraction
public import KiwiLean.SpeyerP2bcSupport.P2cActualCubicGlobal

@[expose] public section
namespace KiwiLean.Speyer.Structure
open KiwiLean.Speyer Matroid Polynomial Set
open scoped Classical BigOperators Polynomial

theorem filtered_product_coeff_two_neg {I : Type*} (A : Finset I) (z : I→ℝ) :
    (∏ i ∈ A, (1+C (-z i)*X)).coeff 2 =
      (∏ i ∈ A, (1+C (z i)*X)).coeff 2 := by
  rw [prod_one_CX_coeff,prod_one_CX_coeff]
  apply Finset.sum_congr rfl
  intro S hs
  rw [Finset.prod_neg,(Finset.mem_powersetCard.mp hs).2]
  norm_num

theorem orderDegreeWeight_cubic_raw {n : ℕ} (M : Matroid (Fin (n+2))) (hg : M.E=univ)
    (z : Fin (n+2)→ℝ) (s : FinOrder (n+2)) :
    orderDegreeWeight M z s 3 =
      cubicNumerator (orderBasisFlag M s) (z ∘ s) (Fin.last (n+1)) (M.eRank.toNat-3) /
        adjacentDenom (List.ofFn (z ∘ s)) := by
  rw [orderDegreeWeight,orderA_card M hg s,cubicNumerator,adjacentDenom_ofFn]
  have qb : quotientProduct (orderBasisFlag M s) (z ∘ s) = ∏ k ∈ orderQ M s, z (s k) := by
    simp only [quotientProduct,orderQ,Finset.prod_filter,Function.comp_apply]
    apply Finset.prod_congr rfl
    intro k _
    cases orderBasisFlag M s k <;> rfl
  have ba : basisFactor (orderBasisFlag M s) (z ∘ s) = ∏ k ∈ orderA M s, (1+C (-z (s k))*X) := by
    rw [basisFactor,orderA,Finset.prod_filter]
    rfl
  have qt : filteredRoots (orderBasisFlag M s) (z ∘ s) (Fin.last (n+1)) =
      ∏ k ∈ orderW M s, (1+C (z (s k))*X) := by
    rw [filteredRoots,orderW,Finset.prod_filter,orderQ,Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro k _
    have E : k = Fin.last (n+1) ↔ k.val=n+1 := ⟨fun h=>congrArg Fin.val h,fun h => Fin.ext h⟩
    cases orderBasisFlag M s k <;> by_cases he : k.val=n+1 <;> simp [E,he]
  rw [qb,ba,qt,filtered_product_coeff_two_neg]
  rfl

theorem actualG_connected_cubic_as_raw {E : Type*} [Finite E] {n : ℕ}
    (M : Matroid E) (hm : CircuitConnected M) (f : Fin (n+2)→E)
    (hf : Function.Injective f) (hg : range f=M.E) (hr : 3≤M.eRank.toNat)
    (z : Fin (n+2)→ℝ) (hz : Function.Injective z) :
    (actualG M).coeff 3 =
      ∑ s : FixedOrder (n+2), localCubic M (List.ofFn (f ∘ s)) (z ∘ s) (M.eRank.toNat-3) := by
  rw [actualG_coeff_positive_degree_connected M hm f hf hg (i:=3) (by omega) hr z hz]
  rw [show (-1:ℝ)^(1+3)=1 by norm_num,one_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [orderDegreeWeight_cubic_raw _ (chart_ground M f hg),chart_rank M f hg]
  unfold localCubic
  rw [show orderBasisFlag (M.comap f) s = (fun i => rankJump M (List.ofFn (f ∘ s)) i.val) from funext (chart_jump M f _)]

#print axioms actualG_connected_cubic_as_raw
end KiwiLean.Speyer.Structure
