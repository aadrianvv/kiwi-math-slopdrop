module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotDiagonal

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid Polynomial
open scoped BigOperators Classical Polynomial

theorem pvToBi_injective : Function.Injective pvToBi := by
  intro P Q e
  apply Polynomial.funext
  intro x
  have H := congrArg (evalBi (1-x) 1) e
  simp only [eval_pvToBi,mul_one,sub_sub_cancel] at H
  exact H

theorem axisBi_eq_actualH_chart {E : Type*} [Finite E] {k : ℕ} (hk : 2 ≤ k)
    (M : Matroid E) (j : Fin k → E) (hj : Function.Injective j) (hJ : range j=M.E)
    (cM : cleanGround M) (T : Fin k → ℝˣ) (ht : Function.Injective T) :
    axisBi T (M.comap j) = pvToBi (actualH M) := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ k =>
      rw [actualH_eq_chart M j hj hJ cM T ht]
      exact f0Bi_eq_H T ht (M.comap j) (chart_ground M j hJ)
        (fun i => (chart_nonloop M j i).mpr (cM _ (hJ ▸ mem_range_self i)).1)
        (fun i => (chart_coloop M j hj hJ i).not.mpr (cM _ (hJ ▸ mem_range_self i)).2)

theorem axisBi_eq_actualH {k : ℕ} (hk : 2 ≤ k) (M : Matroid (Fin k)) (hM : M.E=univ)
    (cM : cleanGround M) (T : Fin k → ℝˣ) (ht : Function.Injective T) :
    axisBi T M = pvToBi (actualH M) := by
  have H : Set.range (@id (Fin k)) = M.E := by rw [range_id,hM]
  simpa only [Matroid.comap_id] using axisBi_eq_actualH_chart hk M id Function.injective_id H cM T ht

#print axioms axisBi_eq_actualH_chart
end KiwiLean.Speyer.Structure
