module

public import KiwiLean.SpeyerP2aSupport.SpeyerQuadraticRoots

@[expose] public section

open scoped BigOperators Polynomial
open Polynomial
namespace KiwiLean.Speyer

noncomputable def previousCoeff (p : ℝ[X]) (d : ℕ) : ℝ :=
  if d = 0 then 0 else p.coeff (d-1)

theorem negRoot_coeff (p : ℝ[X]) (w : ℝ) (d : ℕ) :
    ((1+C (-w)*X)*p).coeff d = p.coeff d - w*previousCoeff p d := by
  rw [append_chern_root,previousCoeff]
  split <;> ring

/-- At the old last position, deletion either keeps its last quotient
root, or promotes it to the basis precisely when it is also the pivot. -/
theorem deletion_trace_and_total {I : Type*} [Fintype I] [DecidableEq I]
    (b : I → Bool) (x : I → ℝ) (p q : I) (hp : b p = false) (hq : b q = false) :
    let D := addBasisAt b p
    quotientTrace b x q = quotientTrace D x q + (if p = q then 0 else x p) ∧
    quotientTotal D x = quotientTrace D x q + (if p = q then 0 else x q) := by
  have H := quotientTotal_add b x p hp
  have hD : addBasisAt b p q = decide (p = q) := by
    by_cases h : p = q
    · simp [addBasisAt,h]
    · simp [addBasisAt,h,Ne.symm h,hq]
  change quotientTrace b x q = quotientTrace (addBasisAt b p) x q +
    (if p = q then 0 else x p) ∧
    quotientTotal (addBasisAt b p) x = quotientTrace (addBasisAt b p) x q +
      (if p = q then 0 else x q)
  rw [quotientTrace_eq b x q,quotientTrace_eq (addBasisAt b p) x q,H,hD,hq]
  by_cases h : p = q
  · subst q
    simp
  · simp [h]
    ring

/-- The actual products and truncated quadratic trace produce the
three scalar numerators in the marked cancellation. -/
theorem quadratic_root_cases {n : ℕ}
    (b : Fin n → Bool) (x : Fin n → ℝ) (p q : Fin n)
    (hp : b p = false) (hq : b q = false)
    (k : Fin (n+1)) (B : Fin (n+1) → Bool) (z : Fin (n+1) → ℝ)
    (hz : ∀ i, z (k.succAbove i) = x i) (d : ℕ) :
    let D := addBasisAt b p
    let P := quotientProduct D x
    let A := (basisFactor b x).coeff d
    let Bprev := previousCoeff (basisFactor b x) d
    let h := quotientTrace D x q
    ((B k = true ∧ (∀ i, B (k.succAbove i) = b i)) →
      quadraticNumerator B z (k.succAbove q) d =
        P * (x p * (A-z k*Bprev) * (h + if p = q then 0 else x p))) ∧
    ((p ≠ q ∧ B k = false ∧ (∀ i, B (k.succAbove i) = D i)) →
      quadraticNumerator B z (k.succAbove q) d =
        P * (z k * (A-x p*Bprev) * (h + z k))) ∧
    ((B k = false ∧ (∀ i, B (k.succAbove i) = D i)) →
      quadraticNumerator B z k d =
        P * (z k * (A-x p*Bprev) * (h + if p = q then 0 else x q))) := by
  dsimp only
  obtain ⟨ht,hs⟩ := deletion_trace_and_total b x p q hp hq
  refine ⟨?_,?_,?_⟩
  · rintro ⟨hmark,hold⟩
    rw [quadraticNumerator, basisFactor_insert k B z b x hold hz,
      quotientProduct_insert k B z b x hold hz,quotientTrace_insert_omit_old k B z b x q hold hz,hmark]
    simp only [ite_true,one_mul,zero_add]
    rw [negRoot_coeff,quotientProduct_add b x p hp,ht]
    ring
  · rintro ⟨_,hmark,hold⟩
    rw [quadraticNumerator, basisFactor_insert k B z _ x hold hz,
      quotientProduct_insert k B z _ x hold hz,quotientTrace_insert_omit_old k B z _ x q hold hz,hmark]
    simp only [Bool.false_eq_true,ite_false,one_mul]
    rw [basisFactor_add b x p hp, negRoot_coeff]
    ring
  · rintro ⟨hmark,hold⟩
    rw [quadraticNumerator, basisFactor_insert k B z _ x hold hz,
      quotientProduct_insert k B z _ x hold hz,quotientTrace_insert_omit_mark k B z _ x hold hz,hmark]
    simp only [Bool.false_eq_true,ite_false,one_mul]
    rw [basisFactor_add b x p hp, negRoot_coeff]
    change z k * quotientProduct (addBasisAt b p) x * _ *
      quotientTotal (addBasisAt b p) x = _
    rw [hs]
    ring

#print axioms quadratic_root_cases
end KiwiLean.Speyer
