module

public import KiwiLean.SpeyerP2aSupport.SpeyerActualGreedyOrders
public import KiwiLean.SpeyerP2aSupport.SpeyerMixedQuadratic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

open scoped BigOperators Polynomial
open Polynomial
namespace KiwiLean.Speyer

noncomputable def basisFactor {I : Type*} [Fintype I] (b : I → Bool) (x : I → ℝ) : ℝ[X] :=
  ∏ z, if b z then 1 + C (-x z) * X else 1

noncomputable def quotientProduct {I : Type*} [Fintype I] (b : I → Bool) (x : I → ℝ) : ℝ :=
  ∏ z, if b z then 1 else x z

noncomputable def quotientTrace {I : Type*} [Fintype I] [DecidableEq I]
    (b : I → Bool) (x : I → ℝ) (omitIndex : I) : ℝ :=
  ∑ z, if !b z && decide (z ≠ omitIndex) then x z else 0

/-- Fixed-point quadratic numerator: basis roots are negated in the
chosen tangent convention, quotient roots are positive coordinates. -/
noncomputable def quadraticNumerator {I : Type*} [Fintype I] [DecidableEq I]
    (b : I → Bool) (x : I → ℝ) (omitIndex : I) (d : ℕ) : ℝ :=
  quotientProduct b x * (basisFactor b x).coeff d * quotientTrace b x omitIndex

theorem basisFactor_insert {n : ℕ} (k : Fin (n+1)) (B : Fin (n+1) → Bool)
    (w : Fin (n+1) → ℝ) (b : Fin n → Bool) (x : Fin n → ℝ)
    (hb : ∀ i, B (k.succAbove i) = b i) (hx : ∀ i, w (k.succAbove i) = x i) :
    basisFactor B w = (if B k then 1+C (-w k)*X else 1) * basisFactor b x := by
  unfold basisFactor
  rw [Fin.prod_univ_succAbove _ k]
  simp only [hb,hx]

theorem quotientProduct_insert {n : ℕ} (k : Fin (n+1)) (B : Fin (n+1) → Bool)
    (w : Fin (n+1) → ℝ) (b : Fin n → Bool) (x : Fin n → ℝ)
    (hb : ∀ i, B (k.succAbove i) = b i) (hx : ∀ i, w (k.succAbove i) = x i) :
    quotientProduct B w = (if B k then 1 else w k) * quotientProduct b x := by
  unfold quotientProduct
  rw [Fin.prod_univ_succAbove _ k]
  simp only [hb,hx]

theorem quotientTrace_insert_omit_old {n : ℕ} (k : Fin (n+1)) (B : Fin (n+1) → Bool)
    (w : Fin (n+1) → ℝ) (b : Fin n → Bool) (x : Fin n → ℝ) (q : Fin n)
    (hb : ∀ i, B (k.succAbove i) = b i) (hx : ∀ i, w (k.succAbove i) = x i) :
    quotientTrace B w (k.succAbove q) = (if B k then 0 else w k) + quotientTrace b x q := by
  unfold quotientTrace
  rw [Fin.sum_univ_succAbove _ k]
  have hk : k ≠ k.succAbove q := (Fin.succAbove_ne k q).symm
  simp only [hb,hx,Fin.succAbove_right_injective.ne_iff]
  cases B k <;> simp [hk]

theorem quotientTrace_insert_omit_mark {n : ℕ} (k : Fin (n+1)) (B : Fin (n+1) → Bool)
    (w : Fin (n+1) → ℝ) (b : Fin n → Bool) (x : Fin n → ℝ)
    (hb : ∀ i, B (k.succAbove i) = b i) (hx : ∀ i, w (k.succAbove i) = x i) :
    quotientTrace B w k = ∑ i, if b i then 0 else x i := by
  unfold quotientTrace
  rw [Fin.sum_univ_succAbove _ k]
  simp only [hb,hx,ne_eq,Fin.succAbove_ne,not_false_eq_true,decide_true,Bool.and_true]
  simp only [not_true_eq_false,decide_false,Bool.and_false,Bool.false_eq_true,ite_false,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  cases b i <;> rfl

def addBasisAt {I : Type*} [DecidableEq I] (b : I → Bool) (p : I) (i : I) : Bool :=
  if i = p then true else b i

theorem basisFactor_add {I : Type*} [Fintype I] [DecidableEq I]
    (b : I → Bool) (x : I → ℝ) (p : I) (hp : b p = false) :
    basisFactor (addBasisAt b p) x = (1 + C (-x p) * X) * basisFactor b x := by
  unfold basisFactor
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p)]
  have hself : addBasisAt b p p = true := by simp [addBasisAt]
  rw [hself]
  have hprod :
      (∏ i ∈ (Finset.univ : Finset I).erase p, if addBasisAt b p i then 1 + C (-x i) * X else 1) =
      (∏ i ∈ (Finset.univ : Finset I).erase p, if b i then 1 + C (-x i) * X else 1) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [addBasisAt,(Finset.mem_erase.mp hi).1]
  rw [hprod,← Finset.mul_prod_erase Finset.univ (fun i => if b i then 1+C (-x i)*X else 1) (Finset.mem_univ p)]
  simp [hp]

theorem quotientProduct_add {I : Type*} [Fintype I] [DecidableEq I]
    (b : I → Bool) (x : I → ℝ) (p : I) (hp : b p = false) :
    quotientProduct b x = x p * quotientProduct (addBasisAt b p) x := by
  unfold quotientProduct
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p)]
  simp only [hp, Bool.false_eq]
  have hprod :
      (∏ i ∈ (Finset.univ : Finset I).erase p, if b i then 1 else x i) =
      (∏ i ∈ (Finset.univ : Finset I).erase p, if addBasisAt b p i then 1 else x i) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [addBasisAt,(Finset.mem_erase.mp hi).1]
  rw [hprod, ← Finset.mul_prod_erase Finset.univ (fun i => if addBasisAt b p i then 1 else x i) (Finset.mem_univ p)]
  simp [addBasisAt]


noncomputable def quotientTotal {I : Type*} [Fintype I] (b : I → Bool) (x : I → ℝ) : ℝ :=
  ∑ i, if b i then 0 else x i

theorem quotientTrace_eq {I : Type*} [Fintype I] [DecidableEq I]
    (b : I → Bool) (x : I → ℝ) (p : I) :
    quotientTrace b x p = quotientTotal b x - (if b p then 0 else x p) := by
  unfold quotientTrace quotientTotal
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  have he : (∑ i ∈ (Finset.univ : Finset I).erase p,
      if !b i && decide (i ≠ p) then x i else 0) =
      (∑ i ∈ (Finset.univ : Finset I).erase p, if b i then 0 else x i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have H := (Finset.mem_erase.mp hi).1
    cases b i <;> simp [H]
  rw [he]
  simp

theorem quotientTotal_add {I : Type*} [Fintype I] [DecidableEq I]
    (b : I → Bool) (x : I → ℝ) (p : I) (hp : b p = false) :
    quotientTotal b x = x p + quotientTotal (addBasisAt b p) x := by
  unfold quotientTotal
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  simp only [hp, Bool.false_eq]
  have hsum :
      (∑ i ∈ (Finset.univ : Finset I).erase p, if b i then 0 else x i) =
      (∑ i ∈ (Finset.univ : Finset I).erase p, if addBasisAt b p i then 0 else x i) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [addBasisAt,(Finset.mem_erase.mp hi).1]
  rw [hsum,← Finset.add_sum_erase Finset.univ (fun i => if addBasisAt b p i then 0 else x i) (Finset.mem_univ p)]
  simp [addBasisAt]

#print axioms basisFactor_insert
#print axioms quotientTrace_insert_omit_old
#print axioms basisFactor_add
#print axioms quotientProduct_add
#print axioms quotientTrace_eq
#print axioms quotientTotal_add
end KiwiLean.Speyer
