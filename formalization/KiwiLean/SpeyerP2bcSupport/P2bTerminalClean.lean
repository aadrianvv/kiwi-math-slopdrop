module

public import KiwiLean.SpeyerP2bcSupport.P2bQuotientDegreeAll
public import KiwiLean.SpeyerP2bcSupport.AllDegreeExtraction

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure Matroid Polynomial Set
open scoped Classical BigOperators Polynomial

theorem local_terminal_top_actual_clean {n : ℕ} (M : Matroid (Fin (n+2))) (hg : M.E=univ)
    (hc : cleanGround M) (hr : 1 ≤ M.eRank.toNat) (z : Fin (n+2) → ℝ)
    (hz : Function.Injective z) :
    (localQuotientPoly M z true).coeff (M.eRank.toNat-1) =
      (-1:ℝ)^(circuitComponentCount M+M.eRank.toNat)*(actualG M).coeff M.eRank.toNat := by
  let r := M.eRank.toNat
  let b := circuitComponentCount M
  have hn (i : Fin (n+2)) : M.IsNonloop i := (hc i (hg ▸ mem_univ i)).1
  have hC (i : Fin (n+2)) : ¬M.IsColoop i := (hc i (hg ▸ mem_univ i)).2
  have hne : M.E ≠ ∅ := by rw [hg]; exact univ_nonempty.ne_empty
  have P := classicalHPoly_coeff_pos M hg hn hC (standardCharacters (n+2))
    (standardCharacters_injective _) z hz hr (le_refl r)
  have hM : M.comap (id : Fin (n+2) → Fin (n+2)) = M := by simp
  have hchart := actualH_eq_chart M id Function.injective_id (by simpa using hg.symm) hc
    (standardCharacters (n+2)) (standardCharacters_injective _)
  rw [hM] at hchart
  change _ = (-1:ℝ)^(b+r) * _
  rw [actualG,ite_eq_right hne,ite_eq_left hc,gFromH_coeff,hchart,P,←mul_assoc,←pow_add,
    show b+r+(circuitComponentCount M+r)=2*(b+r) by simp [b]; omega,pow_mul]
  norm_num only [neg_pow_two,one_pow,one_mul]
  unfold localQuotientPoly
  rw [finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro s _
  rw [coeff_C_mul,adjacentDenom_ofFn]
  change (orderD z s)⁻¹ * _ = _
  unfold orderDegreeWeight
  rw [orderA_card M hg s,Nat.sub_self]
  have hA : (∏ k ∈ orderA M s, (1+C (-z (s k))*X)).coeff 0 = 1 := by
    rw [prod_one_CX_coeff]
    simp
  rw [hA,mul_one,div_eq_mul_inv,mul_comm _ ((orderD z s)⁻¹)]
  congr 1
  have H := eval_symbolicLocalWeight true M (r-1) s z
  rw [symbolicLocalWeight] at H
  have F : quotientPolyWeightMode (K:=ℝ) true s (orderBasisFlag M s) =
      KiwiLean.Speyer.Structure.quotientPolyWeight s (orderBasisFlag M s) := by
    simp only [quotientPolyWeightMode,KiwiLean.Speyer.Structure.quotientPolyWeight,Bool.true_and]
  rw [F,quotientPolyWeight_factor,coeff_C_mul,prod_one_CX_coeff] at H
  simp only [Bool.true_and] at H ⊢
  rw [← H,prod_one_CX_coeff]
  simp [map_prod,map_sum,r]

#print axioms local_terminal_top_actual_clean
end KiwiLean.Speyer.Structure.Cells
