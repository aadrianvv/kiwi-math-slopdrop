module

public import KiwiLean.SpeyerP2aSupport.SpeyerActualQuadraticLocalization
public import KiwiLean.SpeyerP2aFullSupport.SpeyerLinearExtraction

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid Polynomial
open scoped BigOperators Polynomial Classical

noncomputable def linearNumerator {I : Type*} [Fintype I] (B : I → Bool) (x : I → ℝ) (d : ℕ) :=
  quotientProduct B x * (basisFactor B x).coeff d

theorem linear_root_cases {n : ℕ}
    (b : Fin n → Bool) (x : Fin n → ℝ) (p : Fin n) (hp : b p = false)
    (k : Fin (n+1)) (B : Fin (n+1) → Bool) (z : Fin (n+1) → ℝ)
    (hz : ∀ i, z (k.succAbove i) = x i) (d : ℕ) :
    let D := addBasisAt b p
    let P := quotientProduct D x
    let A := (basisFactor b x).coeff d
    let Bprev := previousCoeff (basisFactor b x) d
    ((B k = true ∧ (∀ i, B (k.succAbove i) = b i)) →
      linearNumerator B z d = P*(x p*(A-z k*Bprev))) ∧
    ((B k = false ∧ (∀ i, B (k.succAbove i) = D i)) →
      linearNumerator B z d = P*(z k*(A-x p*Bprev))) := by
  dsimp only
  constructor
  · rintro ⟨hb,hold⟩
    rw [linearNumerator,basisFactor_insert k B z b x hold hz,quotientProduct_insert k B z b x hold hz,hb]
    simp only [ite_true,one_mul]
    rw [negRoot_coeff,quotientProduct_add b x p hp]
    ring
  · rintro ⟨hb,hold⟩
    rw [linearNumerator,basisFactor_insert k B z _ x hold hz,quotientProduct_insert k B z _ x hold hz,hb]
    simp only [Bool.false_eq_true,ite_false,one_mul]
    rw [basisFactor_add b x p hp,negRoot_coeff]
    ring

theorem linear_marked_sum {n j : ℕ} (hn : 0 < n) (hj : 0 < j) (hjn : j ≤ n)
    (w A B : ℝ) (a : ℕ → ℝ) (ht : w ≠ a j) :
    (∑ i∈Finset.range (n+1), insertionWeight n (fun z => 1/(w-a z)) i *
      (if i < j then a j*(A-w*B) else w*(A-a j*B))) = A := by
  let f (z : ℕ) := 1/(w-a z)
  have he : (∑ i ∈ Finset.Ico j (n+1), insertionWeight n f i) = f j := by
    have H := Finset.sum_range_add_sum_Ico (insertionWeight n f) (show j≤n+1 by omega)
    rw [insertion_before_pivot hn hj hjn,Finset.sum_range_succ,insertion_before_pivot hn hn le_rfl] at H
    rw [insertionWeight,ite_eq_right hn.ne',ite_eq_left rfl] at H
    linarith
  let Wt (i : ℕ) := if i<j then a j*(A-w*B) else w*(A-a j*B)
  change (∑ i∈Finset.range (n+1), insertionWeight n f i * Wt i) = A
  rw [←Finset.sum_range_add_sum_Ico _ (show j≤n+1 by omega)]
  have l : (∑ i∈Finset.range j, insertionWeight n f i*Wt i) =
      (∑ i∈Finset.range j, insertionWeight n f i)*(a j*(A-w*B)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i hi => by dsimp only [Wt]; rw [ite_eq_left (Finset.mem_range.mp hi)])
  have r : (∑ i∈Finset.Ico j (n+1), insertionWeight n f i*Wt i) =
      (∑ i∈Finset.Ico j (n+1), insertionWeight n f i)*(w*(A-a j*B)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i hi => by dsimp only [Wt]; rw [ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hi).1)])
  rw [l,r]
  rw [insertion_before_pivot hn hj hjn,he]
  have H := marked_grouped_terminal w (a j) A B (1:ℝ) ht
  dsimp only [f]
  rw [mul_one,mul_one] at H
  linear_combination H

#print axioms linear_marked_sum
end KiwiLean.Speyer.Structure
