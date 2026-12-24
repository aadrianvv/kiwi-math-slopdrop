import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace KiwiLean.P3a
open scoped BigOperators

theorem finite_injective_square_sum_le {ι ν : Type*}
    (S : Finset ι) (V : Finset ν) (f : ι→ν) (hf : Function.Injective f)
    (hV : ∀ i∈S,f i∈V) (a : ν→ℝ) :
    (∑ i∈S,(a (f i))^2)≤∑ j∈V,(a j)^2 := by
  classical
  rw [←Finset.sum_image (f:=fun j => (a j)^2) (g:=f) (fun _ _ _ _ h => hf h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj => by obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj; exact hV i hi)
    (fun _ _ _ => sq_nonneg _)

theorem projective_pattern_correlation_le {ι ν : Type*}
    (S : Finset ι) (V : Finset ν) (f g : ι→ν)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hVf : ∀ i∈S,f i∈V) (hVg : ∀ i∈S,g i∈V) (a : ν→ℝ) :
    (∑ i∈S,a (f i)*a (g i))≤∑ j∈V,(a j)^2 := by
  have H (i : ι) : 2*(a (f i)*a (g i))≤(a (f i))^2+(a (g i))^2 := by
    nlinarith only [sq_nonneg (a (f i)-a (g i))]
  have H' := Finset.sum_le_sum (s:=S) (fun i _ => H i)
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at H'
  have hf' := finite_injective_square_sum_le S V f hf hVf a
  have hg' := finite_injective_square_sum_le S V g hg hVg a
  linarith only [H',hf',hg']

/-- A fixed projective zero-sum pattern of length k+2 contributes at
most the k-th power of the maximum Fourier coefficient times its square mass. -/
theorem projective_pattern_block_bound {ι ν : Type*}
    (S : Finset ι) (V : Finset ν) (f g : ι→ν)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hVf : ∀ i∈S,f i∈V) (hVg : ∀ i∈S,g i∈V)
    (a : ν→ℂ) (k : ℕ) (r : Fin k→ι→ν) (δ : ℝ)
    (hδ : 0≤δ) (hr : ∀ j i, i∈S → ‖a (r j i)‖≤δ) :
    ‖∑ i∈S,a (f i)*a (g i)*(∏ j,a (r j i))‖ ≤ δ^k * ∑ j∈V,‖a j‖^2 := by
  calc
    _ ≤ ∑ i∈S, ‖a (f i)*a (g i)*(∏ j,a (r j i))‖ := norm_sum_le _ _
    _ ≤ ∑ i∈S, ‖a (f i)‖*‖a (g i)‖*δ^k := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul,norm_mul,norm_prod]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      simpa using Finset.prod_le_prod₀ (s:=Finset.univ) (fun j _ => norm_nonneg (a (r j i))) (fun j _ => hr j i hi)
    _ = δ^k * ∑ i∈S, ‖a (f i)‖*‖a (g i)‖ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (projective_pattern_correlation_le S V f g hf hg hVf hVg (fun i => ‖a i‖)) (pow_nonneg hδ _)

#print axioms projective_pattern_block_bound
end KiwiLean.P3a
