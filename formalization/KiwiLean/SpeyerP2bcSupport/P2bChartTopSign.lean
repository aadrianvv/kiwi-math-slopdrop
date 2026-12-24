module

public import KiwiLean.SpeyerP2bcSupport.P2bChartExterior

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure Matroid Set Polynomial
open scoped Classical BigOperators

theorem chartColorCount_total {n : ℕ} (A : Finset (Bool×Fin n)) :
    chartColorCount true A + chartColorCount false A=A.card := by
  have H := Finset.card_filter_add_card_filter_not (s:=A) (p:=fun a=>a.1=true)
  have D : A.filter (fun a=>¬a.1=true) = A.filter (fun a=>a.1=false) := by
    ext a
    cases a.1 <;> simp
  rw [D] at H
  exact H

theorem chartTop_nonpos_of_stable {n : ℕ} (M : Matroid (Fin n)) (w₁ w₂ l u : Fin n→ℝ)
    (hCapture : rawCapturingBox M w₁ w₂ l u) (T : Fin n→ℝˣ) (hT : ∀ i, 0<(T i : ℝ))
    (r c : ℕ)
    (hs : ∀ A : Finset (Bool×Fin n), chartColorCount true A=r → chartColorCount false A=c →
      stableMixedEuler M w₁ w₂ ∅ A≤0) :
    0 ≤ (-1:ℝ)^(r+c+1)*((chartPoly M w₁ w₂ l u (minusTorus T)).coeff c).coeff r := by
  rw [chartPoly_coefficient M w₁ w₂ l u hCapture,Finset.mul_sum]
  apply Finset.sum_nonneg
  intro A _
  by_cases h : chartColorCount true A=r ∧ chartColorCount false A=c
  · rw [ite_eq_left h]
    have ha : A.card=r+c := by rw [←chartColorCount_total A,h.1,h.2]
    have P : (∏ a∈A,(minusTorus T a.2 : ℝ)) = (-1:ℝ)^(r+c)*∏ a∈A,(T a.2 : ℝ) := by
      simp only [minusTorus,Units.val_neg,Finset.prod_neg,ha]
    rw [P]
    have H : (-1:ℝ)^(r+c+1)*((stableMixedEuler M w₁ w₂ ∅ A:ℝ) *
        ((-1:ℝ)^(r+c)*∏ a∈A,(T a.2:ℝ))) =
        -(stableMixedEuler M w₁ w₂ ∅ A:ℝ)*(∏ a∈A,(T a.2:ℝ)) := by
      rw [pow_succ]
      have one : (-1:ℝ)^(r+c)*(-1:ℝ)^(r+c)=1 := by rw [←mul_pow]; norm_num
      linear_combination (-(stableMixedEuler M w₁ w₂ ∅ A:ℝ)*(∏ a∈A,(T a.2:ℝ)))*one
    rw [H]
    exact mul_nonneg (neg_nonneg.mpr (by exact_mod_cast hs A h.1 h.2))
      (Finset.prod_nonneg fun a _=>(hT a.2).le)
  · rw [ite_eq_right h,mul_zero]

#print axioms chartTop_nonpos_of_stable
end KiwiLean.Speyer.Structure.Cells
