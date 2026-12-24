module

public import KiwiLean.SpeyerP2bcSupport.P2bChartExterior
public import KiwiLean.SpeyerP2bcSupport.P2bFacetLeadingTerm

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set Filter Polynomial
open scoped Classical Topology BigOperators

theorem deformed_quotient_factor (t a z : ℝ) :
    1+(-1+t*a)*(1+t*z) = t*(a-z+t*a*z) := by ring

theorem deformed_ratio_factor (t z w : ℝ) (hz : 1+t*z≠0) :
    1-(1+t*w)/(1+t*z) = t*(z-w)/(1+t*z) := by
  field_simp
  ring

theorem deformed_ratioPathDenom {n : ℕ} (z : Fin (n+1)→ℝ) (t : ℝ)
    (hz : ∀ i, 1+t*z i≠0) :
    ratioPathDenom (List.ofFn (fun i=>1+t*z i)) =
      t^n * (∏ i : Fin n, (z i.castSucc-z i.succ)) /
        ∏ i : Fin n, (1+t*z i.castSucc) := by
  rw [ratioPathDenom_ofFn]
  simp only [deformed_ratio_factor _ _ _ (hz _),Finset.prod_div_distrib,Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem deformed_missingLabels {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Finset I) (a z : I→ℝ) (t : ℝ) :
    (∏ i∈Finset.univ\Q, (1+(-1+t*a i)*(1+t*z i))) =
      t^((Finset.univ\Q).card)*(∏ i∈Finset.univ\Q,(a i-z i+t*a i*z i)) := by
  simp only [deformed_quotient_factor,Finset.prod_mul_distrib,Finset.prod_const]

theorem finite_deformation_limit {I : Type*} [Fintype I] (w : I → ℝ)
    (f : I → ℝ → ℝ) (H : ∀ i, Continuous (f i)) (e : I→ℕ)
    (tgt : ℝ → ℝ) (htgt : Continuous tgt)
    (eq : ∀ᶠ t in 𝓝[≠] (0:ℝ), tgt t = ∑ i,w i*t^(e i)*f i t) :
    tgt 0 = ∑ i, if e i=0 then w i*f i 0 else 0 := by
  have K : Continuous (fun t : ℝ=>∑ i,w i*t^(e i)*f i t) := by
    exact continuous_finsetSum _ (fun i _ =>
      ((continuous_const.mul (continuous_id.pow (e i))).mul (H i)))
  have ht : Tendsto tgt (𝓝[≠] (0:ℝ)) (𝓝 (tgt 0)) :=
    htgt.continuousAt.continuousWithinAt
  have hk : Tendsto (fun t : ℝ=>∑ i,w i*t^(e i)*f i t) (𝓝[≠] (0:ℝ))
      (𝓝 (∑ i,w i*0^(e i)*f i 0)) := K.continuousAt.continuousWithinAt
  have h := tendsto_nhds_unique ht (hk.congr' (Filter.EventuallyEq.symm eq))
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : e i=0 <;> simp [he]

theorem eventually_deformation_nonzero {I : Type*} [Finite I] (z : I→ℝ) :
    ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ), t≠0 ∧ ∀ i, 1+t*z i≠0 := by
  have h0 : ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ), t≠0 := eventually_mem_nhdsWithin
  refine Filter.Eventually.and h0 ?_
  apply eventually_nhdsWithin_of_eventually_nhds
  rw [Filter.eventually_all]
  intro i
  have H : Continuous (fun t : ℝ=>1+t*z i) := by fun_prop
  exact H.continuousAt.eventually_ne (by simp)

theorem local_deformed_product {n : ℕ} (M : Matroid (Fin (n+2))) (hg : M.E=univ)
    (s : FinOrder (n+2)) (z : Fin (n+2)→ℝ) (t a : ℝ) :
    localQuotientProduct (orderBasisFlag M s) (fun i=>1+t*z (s i)) (-1+t*a) =
      t^(n+2-M.eRank.toNat) * ∏ i∈orderQ M s, (a-z (s i)+t*a*z (s i)) := by
  unfold localQuotientProduct
  have card : (orderQ M s).card = n+2-M.eRank.toNat := by
    have e := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i=>orderBasisFlag M s i=true)
    change (orderA M s).card+(orderQ M s).card=Finset.univ.card at e
    rw [orderA_card M hg s,Finset.card_univ,Fintype.card_fin] at e
    omega
  rw [←card,orderQ,Finset.prod_filter]
  have H (i : Fin (n+2)) : (if orderBasisFlag M s i then 1 else 1+(-1+t*a)*(1+t*z (s i))) =
      (if ¬(orderBasisFlag M s i = true) then t*(a-z (s i)+t*a*z (s i)) else 1) := by
    by_cases h : orderBasisFlag M s i=true <;> simp [h,deformed_quotient_factor]
  simp only [H,←Finset.prod_filter,Finset.prod_mul_distrib,Finset.prod_const]

#print axioms finite_deformation_limit
#print axioms local_deformed_product
end KiwiLean.Speyer.Structure.Cells
