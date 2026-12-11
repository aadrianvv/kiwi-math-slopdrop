import KiwiLean.FeigenbaumLimit.Wave11FCDFMain
import KiwiLean.FeigenbaumLimit.Wave11FPerronMain
import Mathlib.Analysis.Real.Sqrt

namespace KiwiLean.Wave11F
open Matrix Polynomial KiwiLean.Feigenbaum Filter
open scoped Topology
noncomputable section

theorem feig_multiplicity_at_most_two (n : ℕ) (x : ℝ) :
    (adjacencyReal n).charpoly.roots.count x≤2 := by
  by_cases hn : n=1
  · subst n
    have H : ((X - C 2)*(X+1)^2 : ℝ[X])≠0 := by
      rw [←triangle_charpoly]
      exact (adjacencyReal 1).charpoly_monic.ne_zero
    rw [triangle_charpoly,roots_mul H,roots_X_sub_C,roots_pow,
      show (X+1:ℝ[X])=X+C 1 by simp,roots_X_add_C,Multiset.count_add,Multiset.count_nsmul,
      Multiset.count_singleton,Multiset.count_singleton]
    by_cases h : x=2
    · subst x
      norm_num
    · simp [h]
      split <;> omega
  · have H : n=0 ∨ 2≤n := by omega
    exact ((Multiset.nodup_iff_count_le_one.mp (feigenbaum_simple_spectrum H)) x).trans (by decide)

theorem feigRadius_bound (n : ℕ) (hn : 1≤n) :
    feigRadius n≤((4/3:ℝ)*(n:ℝ)*(n+1)*(n+2))^((1:ℝ)/3) := by
  have H := feigRadius_cubic_bound n hn
  have h₀ : 0≤feigRadius n := by
    rw [radius_eq_topEigen]
    exact ((topEigen_positive_pivots n).1 0 (by omega)).le
  have J := Real.rpow_le_rpow (pow_nonneg h₀ 3) H (by norm_num : (0:ℝ)≤1/3)
  rw [←Real.rpow_natCast_mul h₀,show ((3:ℕ):ℝ)*(1/3)=1 by norm_num,Real.rpow_one] at J
  exact J

theorem feigRadius_ratio : Tendsto (fun n : ℕ => feigRadius n/Real.sqrt n) atTop (𝓝 2) := by
  have hinv : Tendsto (fun n : ℕ => (Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have he : Tendsto (fun n : ℕ => 2*(Real.sqrt (n:ℝ))⁻¹ + 26004*((Real.sqrt (n:ℝ))⁻¹)^2) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_pow (by decide : 2≠0),add_zero] using
      ((tendsto_const_nhds (x:=(2:ℝ))).mul hinv).add
      ((tendsto_const_nhds (x:=(26004:ℝ))).mul (hinv.pow 2))
  rw [Metric.tendsto_atTop] at he ⊢
  intro ε hε
  obtain ⟨N,hN⟩ := he ε hε
  refine ⟨max N 34,?_⟩
  intro n hn
  have hn34 : 34≤n := by omega
  let s := Real.sqrt (n:ℝ)
  have hs : 0<s := Real.sqrt_pos.mpr (by exact_mod_cast (show 0<n by omega))
  have hs' : s≠0 := hs.ne'
  have H := feigRadius_sharp_rate n hn34
  change |feigRadius n-(2*s+2)|≤26004/s at H
  have ht := hN n (by omega)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at ht
  change 2*s⁻¹+26004*(s⁻¹)^2<ε at ht
  rw [Real.dist_eq]
  change |feigRadius n/s-2|<ε
  have E : feigRadius n/s-2=(feigRadius n-(2*s+2))/s+2/s := by field_simp; ring
  rw [E]
  refine (abs_add_le ..).trans_lt ?_
  rw [abs_div,abs_of_pos hs,abs_of_nonneg (by positivity : 0≤2/s)]
  have he : 26004/s/s=(26004:ℝ)*(s⁻¹)^2 := by field_simp
  have hDiv : |feigRadius n-(2*s+2)|/s≤26004/s/s := div_le_div_of_nonneg_right H hs.le
  rw [he] at hDiv
  rw [show (2:ℝ)/s=2*s⁻¹ by ring]
  linarith

#print axioms feigenbaum_cdf_limit
#print axioms feig_multiplicity_at_most_two
#print axioms feigRadius_bound
#print axioms feigRadius_sharp_rate
#print axioms feigRadius_ratio
end
end KiwiLean.Wave11F
