import EulerLogSmoothSplit
import PolydiscSeries

namespace KiwiLean.P3a
open ArithmeticFunction
open scoped BigOperators

theorem smooth_reciprocal_sum_bound (S : Finset ℕ) (hS : ∀ p∈S,p.Prime) :
    ∃ B : ℝ, 0≤B ∧ ∀ T : Finset ℕ,
      (∀ a∈T, a≠0 ∧ a.primeFactors⊆S) → ∑ a∈T,(a:ℝ)⁻¹≤B := by
  classical
  let r (p : S) := (p.val:ℝ)⁻¹
  have hr₀ (p : S) : 0≤r p := by dsimp [r]; positivity
  have hr₁ (p : S) : r p<1 := by
    dsimp [r]
    have H : (1:ℝ)<p.val := by exact_mod_cast (hS p p.property).one_lt
    exact inv_lt_one_of_one_lt₀ H
  let F (v : S→ℕ) : ℝ := ∏ i,r i^v i
  have hF := finite_geometric_product_summable r hr₀ hr₁
  refine ⟨∑' v,F v,tsum_nonneg (fun _ => Finset.prod_nonneg (fun i _ => pow_nonneg (hr₀ i) _)),?_⟩
  intro T hT
  let g (a : ℕ) := valuationVector S a
  have hg : Set.InjOn g ↑T := by
    intro a ha b hb he
    exact (valuationProduct_vector S (hT a ha).1 (hT a ha).2).symm.trans
      ((congrArg (valuationProduct S) he).trans (valuationProduct_vector S (hT b hb).1 (hT b hb).2))
  have he (a : ℕ) (ha : a∈T) : (a:ℝ)⁻¹=F (g a) := by
    conv_lhs => rw [←valuationProduct_vector S (hT a ha).1 (hT a ha).2]
    simp [F,valuationProduct,r,Finset.prod_inv_distrib,inv_pow,g]
  calc
    _ = ∑ a∈T,F (g a) := Finset.sum_congr rfl he
    _ = ∑ v∈T.image g,F v := (Finset.sum_image (f:=F) hg).symm
    _ ≤ _ := hF.sum_le_tsum _ (fun v _ => Finset.prod_nonneg (fun i _ => pow_nonneg (hr₀ i) _))

theorem euler_log_coeff_uniform_bound (e : ArithmeticFunction ℤ) (S : Finset ℕ)
    (hS : ∀ p∈S,p.Prime) (M : ℝ) (hM : 0≤M)
    (he : ∀ n,¬n.primeFactors⊆S → e n=0)
    (hb : ∀ n, ‖(e n:ℂ)‖≤M) :
    ∃ B : ℝ,0≤B ∧ ∀ n, ‖-(complexArithmetic e*reciprocalIndex) n‖≤B := by
  classical
  obtain ⟨C,hC,hC'⟩ := smooth_reciprocal_sum_bound S hS
  have H (a : ℕ) (ha : a≠0) (hSa : a.primeFactors⊆S) :
      ‖-(complexArithmetic e*reciprocalIndex) a‖≤M*C := by
    rw [norm_neg,ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal'
      (f:=fun i j => complexArithmetic e i * reciprocalIndex j)]
    calc
      _ ≤ ∑ j∈a.divisors, ‖complexArithmetic e (a/j) * reciprocalIndex j‖ := norm_sum_le _ _
      _ ≤ ∑ j∈a.divisors,M*(j:ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_mul,complexArithmetic_apply]
        change ‖(e (a/j):ℂ)‖*‖(j:ℂ)⁻¹‖≤_
        rw [norm_inv,Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_right (hb _) (by positivity)
      _ ≤ _ := by
        rw [←Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ hM
        refine hC' _ ?_
        intro j hj
        have hD := (Nat.mem_divisors.mp hj).1
        exact ⟨(fun h => ha (zero_dvd_iff.mp (by simpa only [h] using hD))),(Nat.primeFactors_mono hD ha).trans hSa⟩
  refine ⟨M*C,mul_nonneg hM hC,?_⟩
  intro n
  by_cases hn : n=0
  · simpa [hn] using mul_nonneg hM hC
  obtain ⟨a,m,ha,hm,hEq,hSa,hSm⟩ := signed_smooth_split_exists n hn S
  rw [hEq,euler_log_smooth_times_rough e S he a m ha hm hSm,norm_div,Complex.norm_natCast]
  exact (div_le_self (norm_nonneg _) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm)).trans (H a ha hSa)

#print axioms euler_log_coeff_uniform_bound
end KiwiLean.P3a
