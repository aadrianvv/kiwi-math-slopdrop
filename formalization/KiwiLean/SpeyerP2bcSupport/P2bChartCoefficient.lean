module

public import KiwiLean.SpeyerP2bcSupport.P2bChartPolynomial

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Matroid Set Polynomial
open scoped Classical BigOperators

noncomputable def chartColorCount {n : ℕ} (b : Bool) (A : Finset (Bool×Fin n)) : ℕ :=
  (A.filter fun a=>a.1=b).card

theorem chartLinear_mono (b : Bool) (z : ℝ) :
    chartLinear b z = monomial (if b then 0 else 1) (monomial (if b then 1 else 0) z) := by
  cases b <;> simp [chartLinear,← C_mul_X_pow_eq_monomial]

theorem chartProduct_mono {n : ℕ} (A : Finset (Bool×Fin n)) (T : Fin n→ℝˣ) :
    (∏ a∈A,chartLinear a.1 (T a.2)) =
      monomial (chartColorCount false A) (monomial (chartColorCount true A) (∏ a∈A,(T a.2 : ℝ))) := by
  induction A using Finset.induction_on with
  | empty => simp [chartColorCount]
  | insert a A ha ih =>
    rw [Finset.prod_insert ha,ih,chartLinear_mono,monomial_mul_monomial,monomial_mul_monomial]
    rw [Finset.prod_insert ha]
    obtain ⟨b,i⟩ := a
    have H (v : Bool) : chartColorCount v (insert (b,i) A) =
        (if b=v then 1 else 0)+chartColorCount v A := by
      by_cases hv : b=v
      · subst v
        have hn : (b,i) ∉ A.filter (fun a=>a.1=b) :=
          fun hm=>ha (Finset.mem_filter.mp hm).1
        simp only [chartColorCount,Finset.filter_insert,ite_true,Finset.card_insert_of_notMem hn]
        omega
      · simp [chartColorCount,Finset.filter_insert,hv]
    rw [H false,H true]
    cases b <;> simp

theorem chartPoly_coefficient {n : ℕ} (M : Matroid (Fin n)) (w₁ w₂ l u : Fin n→ℝ)
    (hCapture : rawCapturingBox M w₁ w₂ l u) (T : Fin n→ℝˣ) (r c : ℕ) :
    ((chartPoly M w₁ w₂ l u T).coeff c).coeff r =
      ∑ A : Finset (Bool×Fin n),
        if chartColorCount true A=r ∧ chartColorCount false A=c then
          (stableMixedEuler M w₁ w₂ ∅ A : ℝ)*(∏ a∈A,(T a.2 : ℝ))
        else 0 := by
  rw [chartPoly_expand M w₁ w₂ l u hCapture T,finsetSum_coeff,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro A _
  rw [chartProduct_mono,coeff_C_mul,coeff_monomial]
  by_cases hc : chartColorCount false A=c
  · rw [ite_eq_left hc,coeff_C_mul,coeff_monomial]
    by_cases hr : chartColorCount true A=r
    · simp [hr,hc]
    · simp [hr]
  · simp [hc]

#print axioms chartPoly_coefficient
end KiwiLean.Speyer.Structure.Cells
