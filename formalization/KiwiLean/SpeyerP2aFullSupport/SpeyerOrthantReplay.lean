module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerLatticeEval
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

@[expose] public section

namespace KiwiLean.Speyer.Structure
open scoped BigOperators MonoidAlgebra
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

abbrev AxisGroup (I : Type*) := Multiplicative (I → ℤ)
def axisGen (i : I) : AxisGroup I := Multiplicative.ofAdd (Pi.single i 1)

noncomputable def axisIndicator (T : Finset I) (x : AxisGroup I) : ℚ :=
  @ite ℚ (∀ i, if i ∈ T then x.toAdd i = 0 else 0 ≤ x.toAdd i)
    (Classical.propDecidable _) 1 0

omit [Fintype I] in
theorem axisGen_mul_inv (i : I) (x : AxisGroup I) (j : I) :
    ((axisGen i)⁻¹*x).toAdd j = x.toAdd j - Pi.single (M:=fun _ : I => ℤ) i 1 j := by
  change -(Pi.single (M:=fun _ : I => ℤ) i 1 j)+x.toAdd j = _
  abel

theorem axis_step (T : Finset I) {i : I} (hi : i ∉ T) :
    rootDifference (axisGen i) • axisIndicator T = axisIndicator (insert i T) := by
  funext x
  rw [rootDifference_apply]
  let H := ∀ j, j ≠ i → if j ∈ T then x.toAdd j = 0 else 0 ≤ x.toAdd j
  have P₁ : (∀ j, if j ∈ T then x.toAdd j = 0 else 0 ≤ x.toAdd j)
      ↔ H ∧ 0 ≤ x.toAdd i := by
    constructor
    · intro h
      exact ⟨fun j _ => h j,by simpa [hi] using h i⟩
    · rintro ⟨h,h'⟩ j
      by_cases hj : j=i
      · subst j
        simpa [hi] using h'
      · exact h j hj
  have P₂ : (∀ j, if j ∈ T then ((axisGen i)⁻¹*x).toAdd j = 0
                   else 0 ≤ ((axisGen i)⁻¹*x).toAdd j) ↔ H ∧ 1 ≤ x.toAdd i := by
    constructor
    · intro h
      refine ⟨fun j hj => ?_,?_⟩
      · simpa only [axisGen_mul_inv, Pi.single_eq_of_ne hj,sub_zero] using h j
      · have hh := h i
        simp only [axisGen_mul_inv,Pi.single_eq_same,hi,ite_false] at hh
        omega
    · rintro ⟨h,h'⟩ j
      by_cases hj : j=i
      · subst j
        simp only [axisGen_mul_inv,Pi.single_eq_same,hi,ite_false]
        omega
      · simpa only [axisGen_mul_inv,Pi.single_eq_of_ne hj,sub_zero] using h j hj
  have P₃ : (∀ j, if j ∈ insert i T then x.toAdd j = 0 else 0 ≤ x.toAdd j)
      ↔ H ∧ x.toAdd i = 0 := by
    constructor
    · intro h
      refine ⟨fun j hj => ?_, by simpa using h i⟩
      simpa only [Finset.mem_insert, hj,false_or] using h j
    · rintro ⟨h,h'⟩ j
      by_cases hj : j=i
      · subst j
        simpa using h'
      · simpa only [Finset.mem_insert, hj,false_or] using h j hj
  simp only [axisIndicator,P₁,P₂,P₃]
  by_cases hh : H
  · simp only [hh,true_and]
    by_cases h0 : x.toAdd i = 0
    · simp [h0]
    by_cases h1 : 0 ≤ x.toAdd i
    · have h2 : 1 ≤ x.toAdd i := by omega
      simp [h0,h1,h2]
    · have h2 : ¬ 1 ≤ x.toAdd i := by omega
      simp [h0,h1,h2]
  · simp [hh]

theorem orthant_delta (T : Finset I) :
    (∏ i ∈ T, rootDifference (axisGen i)) • axisIndicator ∅ = axisIndicator T := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    rw [Finset.prod_insert hi,mul_smul,ih,axis_step T hi]

theorem axisIndicator_univ :
    axisIndicator (Finset.univ : Finset I) = (deltaOne : AxisGroup I → ℚ) := by
  funext x
  have H : (∀ i : I, x.toAdd i = 0) ↔ x=1 := by
    constructor
    · intro h
      exact congrArg Multiplicative.ofAdd (funext h)
    · rintro rfl
      intro i
      rfl
  simp [axisIndicator,deltaOne,H]

noncomputable def orthantWitness (φ : ℚ[AxisGroup I] →+* K)
    (h : ∀ i : I, φ (rootDifference (axisGen i)) ≠ 0) :
    EvalWitness etaLattice φ (axisIndicator (I:=I) ∅) where
  den := ∏ i : I, rootDifference (axisGen i)
  num := 1
  regular := by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr (fun i _ => h i)
  certificate := by
    rw [orthant_delta Finset.univ,axisIndicator_univ]
    change (deltaOne : AxisGroup I → ℚ) = (1 : ℚ[AxisGroup I]) • deltaOne
    rw [one_smul]

theorem orthantWitness_value (φ : ℚ[AxisGroup I] →+* K)
    (h : ∀ i : I, φ (rootDifference (axisGen i)) ≠ 0) :
    (orthantWitness φ h).value = (∏ i : I, φ (rootDifference (axisGen i)))⁻¹ := by
  simp [EvalWitness.value,orthantWitness,map_prod]

#print axioms orthantWitness_value
end KiwiLean.Speyer.Structure
