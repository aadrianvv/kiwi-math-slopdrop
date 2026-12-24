module

public import KiwiLean.SpeyerP2bcSupport.P2bRelabelTropicalEuler

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Filter Set Matroid
open scoped Classical Topology BigOperators
variable {n : ℕ}

theorem complement_factor_as_avoidance_sum {U : Type*} [Fintype U] [DecidableEq U]
    (X : U→ℚ) (T : Finset U) :
    (∏ x∈Finset.univ\T,(1-X x)) =
      ∑ A : Finset U,(if Disjoint A T then (1:ℚ) else 0)*((-1:ℚ)^A.card*(∏ a∈A,X a)) := by
  have HK := Finset.prod_add (fun x=>-X x) (fun _ : U=>(1:ℚ)) (Finset.univ\T)
  have Ps : (Finset.univ\T).powerset=(Finset.univ : Finset (Finset U)).filter (fun A=>Disjoint A T) := by
    ext A
    simp only [Finset.mem_powerset,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro H
      exact Finset.disjoint_left.mpr (fun x hx ht=>(Finset.mem_sdiff.mp (H hx)).2 ht)
    · intro H x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,Finset.disjoint_left.mp H hx⟩
  simp only [Finset.prod_const_one,mul_one,Finset.prod_neg,Ps,Finset.sum_filter] at HK
  have Eq : (∏ x∈Finset.univ\T,(1-X x))=∏ x∈Finset.univ\T,(-X x+1) := by
    apply Finset.prod_congr rfl
    intro x _
    ring
  rw [Eq,HK]
  exact Finset.sum_congr rfl (fun A _=>by by_cases h : Disjoint A T <;> simp [h])

noncomputable def fineTropicalCoefficient (M : Matroid (Fin n)) (w₁ w₂ : Fin n→ℝ)
    (A : Finset (Bool×Fin n)) : ℚ :=
  (-1:ℚ)^A.card*stableMixedEuler M w₁ w₂ ∅ A

theorem raw_fine_numerator_expansion (M : Matroid (Fin n)) (w₁ w₂ l u : Fin n→ℝ)
    (hCapture : rawCapturingBox M w₁ w₂ l u) (X : Bool×Fin n→ℚ) :
    let I := RawTropicalProfiles w₁ w₂ l u
    let _ := Fintype.ofFinite I
    ∑ i : I,rawChartWeight w₁ w₂ l u i*(∏ x∈Finset.univ\rawChartTag M w₁ w₂ l u i,(1-X x)) =
      ∑ A : Finset (Bool×Fin n),fineTropicalCoefficient M w₁ w₂ A*(∏ a∈A,X a) := by
  intro I inst
  let : Fintype I := inst
  change (∑ i : I,rawChartWeight w₁ w₂ l u i * (∏ x∈Finset.univ\rawChartTag M w₁ w₂ l u i,(1-X x)))=_
  simp only [complement_factor_as_avoidance_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  unfold fineTropicalCoefficient
  rw [mul_assoc,mul_left_comm]
  have H := stableMixedEuler_from_box M w₁ w₂ l u hCapture ∅ A
  rw [←H,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : Disjoint A (rawChartTag M w₁ w₂ l u i) <;> simp [h]

theorem fineTropicalCoefficient_zero_double {M : Matroid (Fin (n+1))} (w₁ w₂ : Fin (n+1)→ℝ)
    {i : Fin (n+1)} (hi : M.IsNonloop i) {A : Finset (Bool×Fin (n+1))}
    (h₁ : (true,i)∈A) (h₂ : (false,i)∈A) :
    fineTropicalCoefficient M w₁ w₂ A=0 := by
  rw [fineTropicalCoefficient,stableMixedEuler_zero_for_unlabelled M w₁ w₂ hi ∅ A h₁ h₂,mul_zero]

#print axioms raw_fine_numerator_expansion
#print axioms fineTropicalCoefficient_zero_double
end KiwiLean.Speyer.Structure.Cells
