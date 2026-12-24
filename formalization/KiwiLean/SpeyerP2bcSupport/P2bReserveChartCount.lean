module

public import KiwiLean.SpeyerP2bcSupport.P2bReserveChernActual

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set Polynomial
open scoped Classical BigOperators Polynomial

noncomputable def oneSideDeformation {U : Type*} (isFirst : U→Bool) (z : U→ℝ) (Q : Finset U) : ℝ[X] :=
  ∏ i∈Q, ((if isFirst i then X else 0)+C (-z i))

theorem oneSideDeformation_eval {U : Type*} (isFirst : U→Bool) (z : U→ℝ) (Q : Finset U)
    (a : ℝ) :
    (oneSideDeformation isFirst z Q).eval a = ∏ i∈Q, ((if isFirst i then a else 0)-z i) := by
  rw [oneSideDeformation,eval_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases isFirst i <;> simp [sub_eq_add_neg]

theorem oneSideDeformation_coeff_card {U : Type*} (isFirst : U→Bool) (z : U→ℝ)
    (Q : Finset U) :
    (oneSideDeformation isFirst z Q).coeff Q.card = if ∀ i∈Q,isFirst i=true then 1 else 0 := by
  by_cases H : ∀ i∈Q,isFirst i=true
  · rw [ite_eq_left H,oneSideDeformation]
    have K : (∏ i∈Q, ((if isFirst i then (X : ℝ[X]) else 0)+C (-z i))) =
        ∏ i∈Q, (X+C (-z i)) := by
      exact Finset.prod_congr rfl (fun i hi=>by rw [ite_eq_left (H i hi)])
    rw [K,Finset.prod_X_add_C_coeff _ _ le_rfl]
    simp
  · rw [ite_eq_right H,oneSideDeformation]
    push Not at H
    obtain ⟨i,hi,hi'⟩ := H
    classical
    rw [←Finset.insert_erase hi,Finset.prod_insert (Finset.notMem_erase i Q)]
    rw [ite_eq_right hi',zero_add,coeff_C_mul,Finset.card_insert_of_notMem (Finset.notMem_erase i Q)]
    have B : (∏ j∈Q.erase i, ((if isFirst j then (X : ℝ[X]) else 0)+C (-z j))).natDegree≤(Q.erase i).card := by
      apply (natDegree_prod_le _ _).trans
      calc
        _ ≤ ∑ _j∈Q.erase i,(1:ℕ) := Finset.sum_le_sum (fun j _=>by
          by_cases H : isFirst j=true
          · rw [ite_eq_left H]
            exact (natDegree_add_le _ _).trans (by simp)
          · rw [ite_eq_right H,zero_add,natDegree_C]
            decide)
        _ = _ := by simp
    rw [coeff_eq_zero_of_natDegree_lt (B.trans_lt (by omega)),mul_zero]

theorem reserve_eq_oneSide_chart {n : ℕ} (M : Matroid (Fin (n+2))) (hg : M.E=univ)
    (hN : ∀ i,M.IsNonloop i) (z w₁ w₂ l u : Fin (n+2)→ℝ) (hz : Function.Injective z)
    (hgen : LinearIndependent ℚ (w₂-w₁)) (hcap : CapturesShiftedFaces w₁ w₂ l u)
    (k : ℕ) (hk : k+(n+1)=2*(n+2-M.eRank.toNat)) (hr : 1≤M.eRank.toNat)
    (htag : ∀ i : RawTropicalProfiles w₁ w₂ l u,
      k≤(Finset.univ\rawChartTag M w₁ w₂ l u i).card) :
    let I := RawTropicalProfiles w₁ w₂ l u
    let _ := Fintype.ofFinite I
    rankTop (addFreePoint M) =
      ∑ i : I, if (Finset.univ\rawChartTag M w₁ w₂ l u i).card=k ∧
        (∀ x∈Finset.univ\rawChartTag M w₁ w₂ l u i, x.1=true) then
          (rawChartWeight w₁ w₂ l u i : ℝ) else 0 := by
  intro I inst
  let : Fintype I := inst
  let Q (i : I) := Finset.univ\rawChartTag M w₁ w₂ l u i
  have P : cohoFirst M z = ∑ i : I, if (Q i).card=k then
    C (rawChartWeight w₁ w₂ l u i : ℝ) *
      oneSideDeformation Prod.fst (fun x=>z x.2) (Q i) else 0 := by
    apply Polynomial.funext
    intro a
    rw [eval_cohoFirst,chart_radial_deformation M hg w₁ w₂ l u z hgen hcap hz k hk htag a 0]
    simp only [eval_finsetSum]
    congr 1
    funext i
    change _ = Polynomial.eval a (if (Q i).card=k then
      C (rawChartWeight w₁ w₂ l u i : ℝ) *
        oneSideDeformation Prod.fst (fun x=>z x.2) (Q i) else 0)
    by_cases h : (Q i).card=k <;> simp [h, Q, eval_mul, oneSideDeformation_eval]
  rw [←cohoFirst_coeff_free_actual M hg hN z hz k hk hr,P,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i _
  change (if (Q i).card=k then
    C (rawChartWeight w₁ w₂ l u i : ℝ) *
      oneSideDeformation Prod.fst (fun x=>z x.2) (Q i) else 0).coeff k =
    if (Q i).card=k ∧ (∀ x∈Q i, x.1=true) then _ else _
  by_cases h : (Q i).card=k
  · simp only [h,ite_true,true_and,coeff_C_mul]
    rw [←h,oneSideDeformation_coeff_card]
    split <;> simp
  · simp [h]

#print axioms reserve_eq_oneSide_chart
end KiwiLean.Speyer.Structure.Cells
