import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open scoped RealInnerProductSpace

theorem sparse_gram_sum_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (nn : 0 < n) (X : Fin n → E)
    (h : ∀ i j, ⟪X i,X j⟫ ≤ (if i=j then 1 else 0)+1/(n:ℝ)) : ‖∑ i,X i‖^2 ≤ 2*n := by
  have np : (0:ℝ) < n := by exact_mod_cast nn
  rw [←real_inner_self_eq_norm_sq,sum_inner]
  simp_rw [inner_sum]
  calc
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, ((if i=j then 1 else 0)+1/(n:ℝ)) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _=>h i j))
    _ = 2*n := by simp [Finset.sum_add_distrib,nsmul_eq_mul,np.ne'];ring

#print axioms sparse_gram_sum_bound
end KiwiLean.R007.Gaussian
