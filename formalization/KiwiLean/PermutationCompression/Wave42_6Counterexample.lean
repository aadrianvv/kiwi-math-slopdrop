import KiwiLean.PermutationCompression.Wave42_6Main

namespace KiwiLean.Wave42_6

/-- On the square-root dimension sequence, the bound proposed in the source
decays to zero whereas the optimal mean compression stays bounded below. -/
theorem no_uniform_sqrt_ratio_bound (C : ℝ) :
    ∃ d p : ℕ, 2≤d ∧ 0<p ∧ p≤d-1 ∧
      C * Real.sqrt ((p:ℝ)/d) < worstMean (Fin d) p := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 2 (((4096:ℝ)*|C|)^2))
  have hn2R : (2:ℝ)<n := (le_max_left _ _).trans_lt hn
  have hn2 : 2≤n := by exact_mod_cast hn2R.le
  have hn0 : (0:ℝ)<n := by positivity
  have hd : 2≤n*n := by nlinarith
  have hp : n≤n*n-1 := by
    have H : n+1≤n*n := by nlinarith
    omega
  have H := (worstMean_order (α:=Fin (n*n)) (p:=n) (by simpa using hd)
    (by omega) (by simpa using hp)).1
  simp only [Fintype.card_fin,Nat.cast_mul] at H
  rw [Real.sqrt_mul_self (by positivity),div_self (by positivity),min_self,mul_one] at H
  have Hsqrt : (4096:ℝ)*|C|<Real.sqrt (n:ℝ) := by
    apply (Real.lt_sqrt (by positivity)).mpr
    exact (le_max_right _ _).trans_lt hn
  refine ⟨n*n,n,hd,by omega,hp,?_⟩
  apply lt_of_lt_of_le _ H
  simp only [Nat.cast_mul]
  have HR : (n:ℝ)/(n*n) = 1/n := by field_simp
  rw [HR,Real.sqrt_div (by norm_num : (0:ℝ)≤1),Real.sqrt_one]
  rw [mul_one_div]
  exact (div_lt_iff₀ (Real.sqrt_pos.mpr hn0)).mpr (by linarith [le_abs_self C])

#print axioms no_uniform_sqrt_ratio_bound
end KiwiLean.Wave42_6
