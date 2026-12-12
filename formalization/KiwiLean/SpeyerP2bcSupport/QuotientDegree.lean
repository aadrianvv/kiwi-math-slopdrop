module

public import KiwiLean.SpeyerP2bcSupport.QuotientCollision
public import KiwiLean.SpeyerP2bcSupport.PenultimateRegroup

@[expose] public section
namespace KiwiLean.Speyer.Structure
open scoped BigOperators Classical
variable {n : ℕ}

theorem quotientPolyWeight_factor (M : Matroid (Fin (n+2))) (s : FinOrder (n+2)) :
    quotientPolyWeight (K:=ℝ) s (orderBasisFlag M s) =
      Polynomial.C (∏ k ∈ orderQ M s, MvPolynomial.X (s k)) *
        ∏ k ∈ orderW M s, (1 + Polynomial.C (-MvPolynomial.X (s k)) * Polynomial.X) := by
  rw [quotientPolyWeight, map_prod]
  rw [orderW,Finset.prod_filter, ← Finset.prod_mul_distrib, orderQ, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro k _
  cases hb : orderBasisFlag M s k <;> by_cases hl : k.val=n+1 <;> simp [poly_quotientFactor,hl]
  exact (neg_mul (Polynomial.C (MvPolynomial.X (R:=ℝ) (s k))) Polynomial.X).symm

noncomputable def penultimateWeightSymbolic (M : Matroid (Fin (n+2))) (s : FinOrder (n+2)) :
    MvPolynomial (Fin (n+2)) ℝ :=
  (quotientPolyWeight s (orderBasisFlag M s)).coeff (M.eRank.toNat-2)

theorem penultimateWeightSymbolic_degree (M : Matroid (Fin (n+2))) (hG : M.E = Set.univ)
    (s : FinOrder (n+2)) (hr : 2 ≤ M.eRank.toNat) :
    (penultimateWeightSymbolic M s).totalDegree < n+1 := by
  have P (S : Finset (Fin (n+2))) (h : Fin (n+2) → MvPolynomial (Fin (n+2)) ℝ)
      (hh : ∀ i, (h i).totalDegree ≤ 1) : (∏ i ∈ S, h i).totalDegree ≤ S.card :=
    (MvPolynomial.totalDegree_finsetProd S h).trans (by
      simpa using Finset.sum_le_sum (s:=S) (g:=fun _ => 1) (fun i _ => hh i))
  have p (S : Finset (Fin (n+2))) :
      (∏ i ∈ S, (MvPolynomial.X (R:=ℝ) (s i))).totalDegree ≤ S.card :=
    P S _ fun _ => (MvPolynomial.totalDegree_X _).le
  have q (S : Finset (Fin (n+2))) :
      (∏ i ∈ S, - (MvPolynomial.X (R:=ℝ) (s i))).totalDegree ≤ S.card :=
    P S _ fun _ => by simp [MvPolynomial.totalDegree_X]
  rw [penultimateWeightSymbolic,quotientPolyWeight_factor,Polynomial.coeff_C_mul,prod_one_CX_coeff]
  have hQ := orderAQ_card M s
  rw [orderA_card M hG s] at hQ
  have hb : (∑ S ∈ (orderW M s).powersetCard (M.eRank.toNat-2),
      ∏ i ∈ S, - (MvPolynomial.X (R:=ℝ) (s i))).totalDegree ≤ M.eRank.toNat-2 := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
    intro S hS
    exact (q S).trans (Finset.mem_powersetCard.mp hS).2.le
  exact lt_of_le_of_lt (MvPolynomial.totalDegree_mul _ _) (by
    have := p (orderQ M s)
    omega)

theorem eval_penultimateWeightSymbolic (M : Matroid (Fin (n+2))) (s : FinOrder (n+2))
    (z : Fin (n+2) → ℝ) :
    MvPolynomial.eval z (penultimateWeightSymbolic M s) =
      KiwiLean.Speyer.Penultimate.penultimateQWeight M s z := by
  rw [penultimateWeightSymbolic,quotientPolyWeight_factor,Polynomial.coeff_C_mul,prod_one_CX_coeff,
    KiwiLean.Speyer.Penultimate.penultimateQWeight,prod_one_CX_coeff]
  simp [map_prod,map_sum]

theorem penultimate_full_chamber_Q_zero (M : Matroid (Fin (n+2))) (hG : M.E = Set.univ)
    (hC : ∀ i, ¬M.IsColoop i) (hr : 2 ≤ M.eRank.toNat)
    (z : Fin (n+2) → ℝ) (hz : Function.Injective z) :
    (∑ s, KiwiLean.Speyer.Penultimate.penultimateQWeight M s z / orderD z s) = 0 := by
  have H := weighted_chamber_numerator_zero (penultimateWeightSymbolic M)
    (fun s => penultimateWeightSymbolic_degree M hG s hr) (fun s i j hij hadj => by
      have H := congrArg (fun p => Polynomial.coeff p (M.eRank.toNat-2))
          (penultimateWeight_adjacent_collision (K:=ℝ) M s hG hC i j hij hadj)
      simp only [Polynomial.coeff_map] at H
      exact H)
  have S := commonNumerator_evaluate z hz (penultimateWeightSymbolic M) 0 (by simpa using H)
  have he (s : FinOrder (n+2)) :
      MvPolynomial.eval z (pathDen s) = (-1 : ℝ)^(n+1)*orderD z s := by
    simp only [pathDen,orderD,map_prod,map_sub,MvPolynomial.eval_X]
    have hp : (∏ _ : Fin (n+1), (-1:ℝ)) = (-1:ℝ)^(n+1) := by simp
    rw [←hp,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    ring
  simpa only [eval_penultimateWeightSymbolic,he,div_mul_eq_div_div_swap,← Finset.sum_div,
    div_eq_zero_iff, pow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0),or_false] using S

#print axioms penultimate_full_chamber_Q_zero
end KiwiLean.Speyer.Structure
