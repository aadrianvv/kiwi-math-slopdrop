module

public import KiwiLean.SpeyerP2bcSupport.P2cFilteredRoots

@[expose] public section
namespace KiwiLean.Speyer
open Polynomial
open scoped Classical BigOperators Polynomial

noncomputable def cubicNumerator {I : Type*} [Fintype I] [DecidableEq I]
    (b : I → Bool) (x : I → ℝ) (q : I) (d : ℕ) : ℝ :=
  quotientProduct b x * (basisFactor b x).coeff d * (filteredRoots b x q).coeff 2

theorem deletion_filter_two {n : ℕ} (b : Fin n → Bool) (x : Fin n → ℝ) (p q : Fin n)
    (hp : b p=false) :
    (filteredRoots b x q).coeff 2 =
      (filteredRoots (addBasisAt b p) x q).coeff 2 +
        (if p=q then 0 else x p*(filteredRoots (addBasisAt b p) x q).coeff 1) := by
  rw [filteredRoots_remove_basis b x p q hp]
  by_cases H : p=q
  · simp [H]
  · rw [ite_eq_right H,ite_eq_right H,filtered_linear_mult_coeff_two]

theorem cubic_root_cases {n : ℕ}
    (b : Fin n → Bool) (x : Fin n → ℝ) (p q : Fin n)
    (hp : b p = false) (hq : b q = false)
    (k : Fin (n+1)) (B : Fin (n+1) → Bool) (z : Fin (n+1) → ℝ)
    (hz : ∀ i, z (k.succAbove i) = x i) (d : ℕ) :
    let D := addBasisAt b p
    let P := quotientProduct D x
    let A := (basisFactor b x).coeff d
    let Bprev := previousCoeff (basisFactor b x) d
    let h := (filteredRoots D x q).coeff 2
    let v := (filteredRoots D x q).coeff 1
    ((B k = true ∧ (∀ i, B (k.succAbove i) = b i)) →
      cubicNumerator B z (k.succAbove q) d =
        P * (x p * (A-z k*Bprev) * (h + if p = q then 0 else x p*v))) ∧
    ((p ≠ q ∧ B k = false ∧ (∀ i, B (k.succAbove i) = D i)) →
      cubicNumerator B z (k.succAbove q) d =
        P * (z k * (A-x p*Bprev) * (h + z k*v))) ∧
    ((B k = false ∧ (∀ i, B (k.succAbove i) = D i)) →
      cubicNumerator B z k d =
        P * (z k * (A-x p*Bprev) * (h + if p = q then 0 else x q*v))) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rintro ⟨hmark,hold⟩
    rw [cubicNumerator,basisFactor_insert k B z b x hold hz,
      quotientProduct_insert k B z b x hold hz,filteredRoots_insert_omit_old k B z b x q hold hz,hmark]
    simp only [ite_true,one_mul]
    rw [negRoot_coeff,quotientProduct_add b x p hp,deletion_filter_two b x p q hp]
    ring
  · rintro ⟨_,hmark,hold⟩
    rw [cubicNumerator,basisFactor_insert k B z _ x hold hz,
      quotientProduct_insert k B z _ x hold hz,filteredRoots_insert_omit_old k B z _ x q hold hz,hmark]
    simp only [Bool.false_eq_true,ite_false,one_mul]
    rw [basisFactor_add b x p hp,negRoot_coeff,filtered_linear_mult_coeff_two]
    ring
  · rintro ⟨hmark,hold⟩
    rw [cubicNumerator,basisFactor_insert k B z _ x hold hz,
      quotientProduct_insert k B z _ x hold hz,filteredRoots_insert_omit_mark k B z _ x hold hz,hmark]
    simp only [Bool.false_eq_true,ite_false,one_mul]
    rw [basisFactor_add b x p hp,negRoot_coeff,allQuotientRoots_eq_filtered_times_last _ x q]
    by_cases H : p=q
    · subst p
      simp [addBasisAt]
      ring
    · have hq' : addBasisAt b p q=false := by simp [addBasisAt,Ne.symm H,hq]
      simp only [hq',Bool.false_eq_true,ite_false,filtered_linear_mult_coeff_two,ite_eq_right H]
      ring

#print axioms cubic_root_cases
end KiwiLean.Speyer
