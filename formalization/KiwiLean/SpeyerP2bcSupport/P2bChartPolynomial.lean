module

public import KiwiLean.SpeyerP2bcSupport.P2bRawQuotientIdentity
public import KiwiLean.SpeyerP2bcSupport.P2bBivariateEval
public import KiwiLean.SpeyerP2bcSupport.P2bStableRawDemand

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Matroid Set Polynomial
open scoped Classical BigOperators

noncomputable def chartPoly {n : ℕ} (M : Matroid (Fin n)) (w₁ w₂ l u : Fin n→ℝ)
    (T : Fin n→ℝˣ) : QuotientBi := by
  let I := RawTropicalProfiles w₁ w₂ l u
  let _ := Fintype.ofFinite I
  exact ∑ i : I, C (C (rawChartWeight w₁ w₂ l u i : ℝ)) *
    ∏ a ∈ Finset.univ \ rawChartTag M w₁ w₂ l u i, coloredQuotientFactor a.1 (T a.2)

theorem eval_chartPoly {n : ℕ} (M : Matroid (Fin n)) (w₁ w₂ l u : Fin n→ℝ)
    (T : Fin n→ℝˣ) (x y : ℝ) :
    let I := RawTropicalProfiles w₁ w₂ l u
    let _ := Fintype.ofFinite I
    evalQuotientBi x y (chartPoly M w₁ w₂ l u T) =
      ∑ i : I, (rawChartWeight w₁ w₂ l u i : ℝ) *
        ∏ a ∈ Finset.univ \ rawChartTag M w₁ w₂ l u i,
          (1+(if a.1 then x else y)*(T a.2 : ℝ)) := by
  intro I inst
  let : Fintype I := inst
  simp only [chartPoly,map_sum,map_mul,map_prod,evalQuotientBi_C_C,evalQuotientBi_factor]
  rfl

noncomputable def chartLinear (b : Bool) (z : ℝ) : QuotientBi :=
  if b then C (C z * X) else C (C z) * X

theorem coloredQuotientFactor_eq_add (b : Bool) (z : ℝ) :
    coloredQuotientFactor b z = chartLinear b z + 1 := by
  cases b <;> simp [coloredQuotientFactor,chartLinear,add_comm]

theorem chartProduct_expand {U : Type*} [Fintype U] [DecidableEq U]
    (T : Finset U) (v : U → QuotientBi) :
    (∏ a ∈ Finset.univ \ T, (v a+1)) =
      ∑ A : Finset U, (if Disjoint A T then (∏ a∈A,v a) else 0) := by
  have P : (Finset.univ\T).powerset=(Finset.univ : Finset (Finset U)).filter
      (fun A=>Disjoint A T) := by
    ext A
    simp only [Finset.mem_powerset,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro H
      exact Finset.disjoint_left.mpr (fun x hx ht=>(Finset.mem_sdiff.mp (H hx)).2 ht)
    · intro H x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,Finset.disjoint_left.mp H hx⟩
  rw [Finset.prod_add, P, Finset.sum_filter]
  simp only [Finset.prod_const_one,mul_one]

theorem chartPoly_expand {n : ℕ} (M : Matroid (Fin n)) (w₁ w₂ l u : Fin n→ℝ)
    (hCapture : rawCapturingBox M w₁ w₂ l u) (T : Fin n→ℝˣ) :
    chartPoly M w₁ w₂ l u T =
      ∑ A : Finset (Bool×Fin n), C (C (stableMixedEuler M w₁ w₂ ∅ A : ℝ)) *
        ∏ a∈A,chartLinear a.1 (T a.2) := by
  let I := RawTropicalProfiles w₁ w₂ l u
  let : Fintype I := Fintype.ofFinite I
  unfold chartPoly
  simp only [coloredQuotientFactor_eq_add,chartProduct_expand,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  have H := stableMixedEuler_from_box M w₁ w₂ l u hCapture ∅ A
  simp only [Finset.empty_subset,true_and] at H
  rw [←H]
  simp only [Rat.cast_sum,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : Disjoint A (rawChartTag M w₁ w₂ l u i) <;> simp [h]

#print axioms chartPoly_expand
end KiwiLean.Speyer.Structure.Cells
