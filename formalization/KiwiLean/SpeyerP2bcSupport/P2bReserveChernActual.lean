module

public import KiwiLean.SpeyerP2bcSupport.P2bReserveLeadingChart
public import KiwiLean.SpeyerP2bcSupport.LocalPrefixActual

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure Matroid Set Polynomial
open scoped Classical BigOperators Polynomial

theorem orderQ_card_rank {n : ℕ} (M : Matroid (Fin (n+2))) (hg : M.E=univ) (s : FinOrder (n+2)) :
    (orderQ M s).card = n+2-M.eRank.toNat := by
  have e := Finset.card_filter_add_card_filter_not (s:=Finset.univ)
    (fun i=>orderBasisFlag M s i=true)
  change (orderA M s).card+(orderQ M s).card=Finset.univ.card at e
  rw [orderA_card M hg s,Finset.card_univ,Fintype.card_fin] at e
  omega

theorem cohoDenom_orderD {n : ℕ} (z : Fin (n+2)→ℝ) (s : FinOrder (n+2)) :
    cohoDenom (z ∘ s)=(-1:ℝ)^(n+1)*orderD z s := by
  unfold cohoDenom orderD
  simp only [Function.comp_apply]
  calc
    _ = ∏ i : Fin (n+1), (-1:ℝ)*(z (s i.succ)-z (s i.castSucc)) := by
      exact Finset.prod_congr rfl fun _ _=> by ring
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const, Finset.card_univ, Fintype.card_fin]


noncomputable def cohoFirst {n : ℕ} (M : Matroid (Fin (n+2))) (z : Fin (n+2)→ℝ) : ℝ[X] :=
  ∑ s : FinOrder (n+2),
    C ((∏ i∈orderQ M s, (-z (s i))) / cohoDenom (z ∘ s)) *
      ∏ i∈orderQ M s,(X+C (-z (s i)))

theorem eval_cohoFirst {n : ℕ} (M : Matroid (Fin (n+2))) (z : Fin (n+2)→ℝ) (a : ℝ) :
    (cohoFirst M z).eval a = cohoChart M z a 0 := by
  simp only [cohoFirst,cohoChart,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_add,eval_X,zero_add,
    sub_eq_add_neg]
  exact Finset.sum_congr rfl (fun _ _=>by ring)

theorem local_unfiltered_numerator {n : ℕ} (M : Matroid (Fin (n+2)))
    (s : FinOrder (n+2)) (z : Fin (n+2)→ℝ) :
    (∏ j, poly_quotientFactor (z (s j)) (orderBasisFlag M s j) false) =
      C (∏ i∈orderQ M s,z (s i)) * ∏ i∈orderQ M s,(1+C (-z (s i))*X) := by
  rw [map_prod,←Finset.prod_mul_distrib,orderQ,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  cases orderBasisFlag M s i <;> simp [poly_quotientFactor]

theorem cohoFirst_coeff_free_actual {n : ℕ} (M : Matroid (Fin (n+2))) (hg : M.E=univ)
    (hN : ∀ i,M.IsNonloop i) (z : Fin (n+2)→ℝ) (hz : Function.Injective z)
    (k : ℕ) (hk : k+(n+1)=2*(n+2-M.eRank.toNat))
    (hr : 1≤M.eRank.toNat) :
    (cohoFirst M z).coeff k=rankTop (addFreePoint M) := by
  let r := M.eRank.toNat
  let c := n+2-r
  have hbound := eRank_nat_le_size M hg
  have h₀ : k≤c := by dsimp [c,r] at *; omega
  have hcr : c-k=r-1 := by dsimp [c,r] at *; omega
  have sig : (-1:ℝ)^c / (-1:ℝ)^(n+1) = (-1:ℝ)^(1+r) := by
    apply (div_eq_iff (pow_ne_zero _ (by norm_num))).mpr
    rw [←pow_add]
    have K : 1+r+(n+1)=c+2*(r) := by dsimp [c,r]; omega
    rw [K,pow_add,pow_mul]
    norm_num
  have loc := local_prefix_top_free_actual M hg hN hr z hz
  change (localQuotientPoly M z false).coeff (r-1)=(-1:ℝ)^(1+r)*
    (actualG (addFreePoint M)).coeff r at loc
  have G : rankTop (addFreePoint M)=(actualG (addFreePoint M)).coeff r := by
    rw [rankTop,addFreePoint_rank_eq M hg]
  rw [G,←show (-1:ℝ)^(1+r)*((localQuotientPoly M z false).coeff (r-1))=
      (actualG (addFreePoint M)).coeff r by rw [loc,←mul_assoc,←pow_add,←two_mul,pow_mul]; norm_num]
  unfold cohoFirst localQuotientPoly
  rw [finsetSum_coeff,finsetSum_coeff,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have cs : (orderQ M s).card=c := orderQ_card_rank M hg s
  rw [coeff_C_mul,coeff_C_mul,cohoDenom_orderD,adjacentDenom_ofFn]
  simp only [Bool.false_and,local_unfiltered_numerator,coeff_C_mul]
  have V := Vieta_real_scaled_coeff (orderQ M s) (fun i=>-z (s i)) 1
    (k:=k) (by rwa [cs])
  simp only [one_mul,one_pow] at V
  rw [cs,hcr] at V
  rw [V]
  have negprod : (∏ i∈orderQ M s, -z (s i))=(-1:ℝ)^c*∏ i∈orderQ M s,z (s i) := by
    calc
      _ = ∏ i∈orderQ M s, (-1:ℝ)*z (s i) :=
        Finset.prod_congr rfl (fun _ _=>by ring)
      _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const,cs]
  have d : (∏ x : Fin (n+1), ((z ∘ s) x.succ - (z ∘ s) x.castSucc)) = orderD z s := rfl
  rw [d,negprod,←div_mul_div_comm,sig]
  ring

#print axioms cohoFirst_coeff_free_actual
end KiwiLean.Speyer.Structure.Cells
