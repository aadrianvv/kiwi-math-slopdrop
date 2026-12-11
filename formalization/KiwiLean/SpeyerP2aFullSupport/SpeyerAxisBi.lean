module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotGlobal

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid Polynomial
open scoped BigOperators Classical Polynomial

noncomputable def axisBi : {k : ℕ} → (Fin k → ℝˣ) → Matroid (Fin k) → BiPoly
  | 0, _, _ => 0
  | 1, _, _ => 0
  | _+2, T, M => f0Bi T M

theorem axisSum_eq_classical {k : ℕ} (T : Fin (k+2) → ℝˣ) (ht : Function.Injective T)
    (M : Matroid (Fin (k+2))) (hM : M.E=univ) (u v : ℝ) :
    axisSum T ht M hM u v = classicalF0 T ht M hM u v := by
  unfold axisSum classicalF0
  rw [←Finset.sum_subtype_eq_sum_filter]
  apply Finset.sum_congr (by ext; simp)
  intro x _
  rw [mul_comm]
  congr 1
  simp only [allAxisWeight,exteriorWeight,axisWeight_bit]

theorem axisBi_eval {k : ℕ} (hk : 2≤k) (T : Fin k → ℝˣ) (ht : Function.Injective T)
    (M : Matroid (Fin k)) (hM : M.E=univ) (u v : ℝ) :
    evalBi u v (axisBi T M) = axisSum T ht M hM u v := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ k =>
      rw [axisSum_eq_classical]
      exact f0Bi_eval T ht M hM u v

theorem axisBi_diagonal {k : ℕ} (hk : 2≤k) (T : Fin k → ℝˣ) (ht : Function.Injective T)
    (M : Matroid (Fin k)) (hM : M.E=univ) (hc : cleanGround M) :
    Diagonal (axisBi T M) := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ k =>
      exact f0Bi_diagonal T ht M hM (fun i => (hc i (hM ▸ mem_univ i)).1)
        (fun i => (hc i (hM ▸ mem_univ i)).2)

theorem diagonal_mul {P Q : BiPoly} (hP : Diagonal P) (hQ : Diagonal Q) :
    Diagonal (P*Q) := by
  intro i j hij
  rw [coeff_mul, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro a ha
  have ea := Finset.mem_antidiagonal.mp ha
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro b hb
  have eb := Finset.mem_antidiagonal.mp hb
  by_cases he : a.1=b.1
  · rw [hQ _ _ (by omega),mul_zero]
  · rw [hP _ _ he,zero_mul]

#print axioms axisBi_eval
#print axioms axisBi_diagonal
#print axioms diagonal_mul
end KiwiLean.Speyer.Structure
