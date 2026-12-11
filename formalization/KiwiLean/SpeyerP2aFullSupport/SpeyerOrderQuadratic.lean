module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerHPolynomial
public import KiwiLean.SpeyerP2aFullSupport.SpeyerPoleExtraction

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Polynomial
open scoped BigOperators Polynomial Classical

noncomputable def orderA {n : ℕ} (M : Matroid (Fin (n+2))) (s : FinOrder (n+2)) :
    Finset (Fin (n+2)) := Finset.univ.filter fun k => orderBasisFlag M s k = true

noncomputable def orderQ {n : ℕ} (M : Matroid (Fin (n+2))) (s : FinOrder (n+2)) :
    Finset (Fin (n+2)) := Finset.univ.filter fun k => ¬orderBasisFlag M s k = true

noncomputable def orderW {n : ℕ} (M : Matroid (Fin (n+2))) (s : FinOrder (n+2)) :
    Finset (Fin (n+2)) := (orderQ M s).filter fun k => k.val ≠ n+1

noncomputable def orderD {n : ℕ} (a : Fin (n+2) → ℝ) (s : FinOrder (n+2)) : ℝ :=
  ∏ k : Fin (n+1), (a (s k.succ)-a (s k.castSucc))

theorem Vieta_real_scaled_coeff {I : Type*} (A : Finset I) (a : I → ℝ)
    (h : ℝ) {k : ℕ} (hk : k≤A.card) :
    (∏ i∈A, ((X : ℝ[X])+C (h*a i))).coeff k =
       h^(A.card-k) * (∏ i∈A, (1+C (a i)*X)).coeff (A.card-k) := by
  rw [Finset.prod_X_add_C_coeff _ _ hk, prod_one_CX_coeff, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hs
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hs).2]

theorem lin_order_poly {n : ℕ} (M : Matroid (Fin (n+2))) (a : Fin (n+2) → ℝ)
    (h : ℝ) (s : FinOrder (n+2)) :
    hOrderPoly M (fun i => 1-h*a i) s =
    C ((h^(n+1)*orderD a s)⁻¹ *
      (h^(orderQ M s).card * ∏ k∈orderQ M s, a (s k)) *
      ∏ k∈orderW M s, (1-h*a (s k))) *
    ∏ k∈orderA M s, (X+C (h * -a (s k))) := by
  rw [hOrderPoly, linCharacter_den]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun k => orderBasisFlag M s k = true)]
  change C ((h^(n+1)*orderD a s)⁻¹) *
    ((∏ k∈ orderA M s, hFactor (1-h*a (s k)) (orderBasisFlag M s k) (decide (k.val=n+1))) *
     ∏ k∈orderQ M s, hFactor (1-h*a (s k)) (orderBasisFlag M s k) (decide (k.val=n+1))) = _
  have ea : (∏ k∈orderA M s, hFactor (1-h*a (s k)) (orderBasisFlag M s k) (decide (k.val=n+1))) =
      ∏ k∈orderA M s, (X+C (h * -a (s k))) := by
    apply Finset.prod_congr rfl
    intro k hk
    have H := (Finset.mem_filter.mp hk).2
    rw [H]
    simp only [hFactor, ite_true]
    congr 2
    ring
  have eq : (∏ k∈orderQ M s, hFactor (1-h*a (s k)) (orderBasisFlag M s k) (decide (k.val=n+1))) =
      C ((h^(orderQ M s).card * ∏ k∈orderQ M s, a (s k)) *
        ∏ k∈orderW M s, (1-h*a (s k))) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    simp only [orderW, Finset.prod_filter, ← Finset.prod_mul_distrib, map_prod]
    apply Finset.prod_congr rfl
    intro k hk
    have H : orderBasisFlag M s k = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hk).2
    rw [H]
    dsimp [hFactor]
    by_cases Hk : k.val=n+1 <;> simp [Hk]
  rw [ea, eq]
  simp only [map_mul]
  ac_rfl

theorem orderAQ_card {n : ℕ} (M : Matroid (Fin (n+2))) (s : FinOrder (n+2)) :
    (orderA M s).card + (orderQ M s).card = n+2 := by
  simp only [orderA, orderQ, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

noncomputable def orderQuadWeight {n : ℕ} (M : Matroid (Fin (n+2))) (a : Fin (n+2) → ℝ)
    (s : FinOrder (n+2)) : ℝ :=
  (∏ k∈orderQ M s, a (s k)) *
    (∏ k∈orderA M s, (1+C (-a (s k))*X)).coeff ((orderA M s).card-2) / orderD a s

theorem orderD_ne_zero {n : ℕ} (a : Fin (n+2) → ℝ) (ha : Function.Injective a)
    (s : FinOrder (n+2)) : orderD a s ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro k _ H
  have H' := s.injective (ha (sub_eq_zero.mp H))
  have J := congrArg Fin.val H'
  simp at J

theorem orderQuad_scaled {n : ℕ} (M : Matroid (Fin (n+2))) (a : Fin (n+2) → ℝ)
    (ha : Function.Injective a) (h : ℝ) (hh : h ≠ 0) (s : FinOrder (n+2))
    (hA : 2≤(orderA M s).card) :
    h * (hOrderPoly M (fun i => 1-h*a i) s).coeff 2 =
      orderQuadWeight M a s * ∏ k∈orderW M s, (1-h*a (s k)) := by
  rw [lin_order_poly,coeff_C_mul,Vieta_real_scaled_coeff _ (fun k => -a (s k)) _ hA]
  unfold orderQuadWeight
  have hp : (orderQ M s).card + ((orderA M s).card-2) + 1 = n+1 := by
    have := orderAQ_card M s
    omega
  have hD := orderD_ne_zero a ha s
  field_simp
  rw [←hp,pow_add,pow_add,pow_one]
  ring

#print axioms orderQuad_scaled
end KiwiLean.Speyer.Structure
