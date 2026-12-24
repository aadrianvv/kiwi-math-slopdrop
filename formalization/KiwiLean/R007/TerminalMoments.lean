import KiwiLean.R007.GeometricFourier
/-! Raw moments of the actual geometric wing coordinates. The uniform
centered third-moment estimate is the non-Gaussian input for the
central Fourier comparison; the variance is computed, not postulated. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Finset

private theorem success_pos (p:unitInterval) (hp:p≠0) : 0<(p:ℝ) :=
  lt_of_le_of_ne p.property.1 (by intro h; apply hp; apply Subtype.ext; exact h.symm)

theorem geom_integrable_pow (p:unitInterval) (hp:p≠0) (k:ℕ) :
    Integrable (fun n:ℕ=>(n:ℝ)^k) (geometricMeasure p) := by
  apply (integrable_geometricMeasure_iff hp).mpr
  have hr : ‖1-(p:ℝ)‖<1 := by rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr p.property.2)]; linarith [success_pos _ hp]
  have H := (summable_pow_mul_geometric_of_norm_lt_one k hr).mul_left (p:ℝ)
  refine H.congr fun n=>?_
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
  ring

theorem geom_expect_pow (p:unitInterval) (hp:p≠0) (k:ℕ) :
    (∫ n:ℕ,(n:ℝ)^k ∂geometricMeasure p) = (p:ℝ)*
      ∑j ∈ range (k+1), (Nat.stirlingSecond k j:ℝ)*(j.factorial:ℝ)*(1-(p:ℝ))^j/(p:ℝ)^(j+1) := by
  have hr : ‖1-(p:ℝ)‖<1 := by rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr p.property.2)]; linarith [success_pos _ hp]
  rw [integral_geometricMeasure hp]
  calc
    _ = ∑' n:ℕ, (p:ℝ)*((n:ℝ)^k*(1-(p:ℝ))^n) := by
      apply tsum_congr; intro n; rw [smul_eq_mul]; ring
    _ = _ := by
      simpa only [sub_sub_cancel] using ((hasSum_pow_mul_geometric_of_norm_lt_one k hr).mul_left (p:ℝ)).tsum_eq

theorem geom_mean (p:unitInterval) (hp:p≠0) :
    (∫ n:ℕ,(n:ℝ) ∂geometricMeasure p)=(1-(p:ℝ))/(p:ℝ) := by
  have h := geom_expect_pow p hp 1
  norm_num [Finset.sum_range_succ,Nat.stirlingSecond,Nat.factorial] at h
  rw [h]; field_simp [(success_pos p hp).ne']

theorem geom_square (p:unitInterval) (hp:p≠0) :
    (∫ n:ℕ,(n:ℝ)^2 ∂geometricMeasure p)=(1-(p:ℝ))*(2-(p:ℝ))/(p:ℝ)^2 := by
  have h := geom_expect_pow p hp 2
  norm_num [Finset.sum_range_succ,Nat.stirlingSecond,Nat.factorial] at h
  rw [h]; field_simp [(success_pos p hp).ne']; ring

theorem geom_cube (p:unitInterval) (hp:p≠0) :
    (∫ n:ℕ,(n:ℝ)^3 ∂geometricMeasure p)=
      (1-(p:ℝ))*(6-6*(p:ℝ)+(p:ℝ)^2)/(p:ℝ)^3 := by
  have h := geom_expect_pow p hp 3
  norm_num [Finset.sum_range_succ,Nat.stirlingSecond,Nat.factorial] at h
  rw [h]; field_simp [(success_pos p hp).ne']; ring

theorem geom_centered_variance (p:unitInterval) (hp:p≠0) :
    (∫ n:ℕ,((n:ℝ)-(1-(p:ℝ))/(p:ℝ))^2 ∂geometricMeasure p)=
      (1-(p:ℝ))/(p:ℝ)^2 := by
  let m := (1-(p:ℝ))/(p:ℝ)
  have i1 : Integrable (fun n:ℕ=>(n:ℝ)) (geometricMeasure p) := by simpa using geom_integrable_pow p hp 1
  have i2 := geom_integrable_pow p hp 2
  change (∫ n:ℕ,((n:ℝ)-m)^2 ∂geometricMeasure p) = _
  have E : (fun n:ℕ=>((n:ℝ)-m)^2) = fun n:ℕ=>(n:ℝ)^2-(2*m)*(n:ℝ)+m^2 := by funext n;ring
  rw [E]
  change ∫ n:ℕ, (((fun n:ℕ=>(n:ℝ)^2) - (fun n:ℕ=>(2*m)*(n:ℝ))) n) + m^2 ∂geometricMeasure p = _
  rw [integral_add (i2.sub (i1.const_mul (2*m))) (integrable_const _)]
  simp only [Pi.sub_apply]
  rw [integral_sub i2 (i1.const_mul (2*m)),integral_const_mul,integral_const,probReal_univ,one_smul,
    geom_square p hp,geom_mean p hp]
  dsimp [m]; field_simp [(success_pos p hp).ne']; ring

#print axioms geom_integrable_pow
#print axioms geom_cube
#print axioms geom_centered_variance
end KiwiLean.R007.BlockFourier
