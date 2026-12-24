import SUnitMomentBlockBound
import FiniteFourierMoments

namespace KiwiLean.P3a
open scoped BigOperators

theorem finite_real_pattern_block_bound {ι ν : Type*}
    (S : Finset ι) (V : Finset ν) (f g : ι→ν)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hVf : ∀ i∈S,f i∈V) (hVg : ∀ i∈S,g i∈V)
    (a : ν→ℝ) (ha : ∀ i,0≤a i) (k : ℕ) (r : Fin k→ι→ν) (δ : ℝ)
    (hδ : 0≤δ) (hr : ∀ j i, i∈S → a (r j i)≤δ) :
    (∑ i∈S,a (f i)*a (g i)*(∏ j,a (r j i))) ≤ δ^k * ∑ j∈V,(a j)^2 := by
  calc
    _ ≤ ∑ i∈S,a (f i)*a (g i)*δ^k := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (ha _) (ha _))
      simpa using Finset.prod_le_prod₀ (s:=Finset.univ) (fun j _ => ha (r j i)) (fun j _ => hr j i hi)
    _ = δ^k * ∑ i∈S,a (f i)*a (g i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro _ _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (projective_pattern_correlation_le S V f g hf hg hVf hVg a) (pow_nonneg hδ _)

open scoped Classical in
noncomputable def projectivePatternTuples {ν : Type*} [Fintype ν]
    (k : ℕ) (f : ν→ℚ) (r : Fin (k+2)→ℚ) : Finset (Fin (k+2)→ν) :=
  Finset.univ.filter (fun v => ∀ j,f (v j)=r j*f (v 0))

theorem fixed_projective_tuple_sum_bound {ν : Type*} [Fintype ν]
    (k : ℕ) (f : ν→ℚ) (hf : Function.Injective f)
    (r : Fin (k+2)→ℚ) (hr : ∀ j,r j≠0)
    (a : ν→ℝ) (ha : ∀ i,0≤a i) (δ : ℝ) (hδ : 0≤δ) (hA : ∀ i,a i≤δ) :
    (∑ v∈projectivePatternTuples k f r,∏ i,a (v i)) ≤ δ^k * ∑ n,(a n)^2 := by
  classical
  let T := projectivePatternTuples k f r
  have H (v : T) (j : Fin (k+2)) : f (v.val j)=r j*f (v.val 0) :=
    (Finset.mem_filter.mp v.property).2 j
  have hI (j : Fin (k+2)) : Function.Injective (fun v : T => v.val j) := by
    intro v w he
    have H' := congrArg f he
    rw [H v j,H w j] at H'
    have h₀ := mul_left_cancel₀ (hr j) H'
    apply Subtype.ext
    funext j'
    apply hf
    rw [H v j',H w j',h₀]
  have H' := finite_real_pattern_block_bound T.attach Finset.univ (fun v : T => v.val 0)
    (fun v : T => v.val (0 : Fin (k+1)).succ) (hI _) (hI _)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    a ha k (fun j v => v.val j.succ.succ) δ hδ (fun j v _ => hA (v.val j.succ.succ))
  change (∑ v∈T,∏ i,a (v i)) ≤ _
  rw [←Finset.sum_attach T]
  convert H' using 1
  apply Finset.sum_congr rfl
  intro v _
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
  ring

#print axioms fixed_projective_tuple_sum_bound
end KiwiLean.P3a
