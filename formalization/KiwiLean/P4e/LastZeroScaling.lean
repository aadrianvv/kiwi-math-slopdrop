import KiwiLean.P4a.MovingOriginal
import KiwiLean.P4e.SignPersistence

/-! Scale a sign test on the enlarged physical window [1,1/x]
back to [x,1]. This is a path-law identity, not merely equality
at a fixed collection of times. -/
namespace KiwiLean.P4e
open Set ProbabilityTheory MeasureTheory KiwiLean.P4b KiwiLean.P4a
open scoped unitInterval
noncomputable section

variable {H : ℝ} (F : FBM H)

theorem normalized_block_law {T : ℝ} (hT : 0 < T) :
    F.μ.map (fun ω ↦ (T^H)⁻¹ • F.block T ω) = F.μ.map (F.block 1) := by
  let L : Trajectory →L[ℝ] Trajectory := (T^H)⁻¹ • ContinuousLinearMap.id ℝ Trajectory
  have hL : HasGaussianLaw (fun ω ↦ (T^H)⁻¹ • F.block T ω) F.μ :=
    (F.block_law T).map_fun L
  apply gaussian_paths_eq hL (F.block_law 1)
  · intro s
    change (∫ ω, (T^H)⁻¹ * F.B (T*s) ω ∂F.μ) = _
    rw [integral_const_mul,F.centered,block_center,mul_zero]
  · intro s t
    change (∫ ω, (T^H)⁻¹ * F.B (T*s) ω * ((T^H)⁻¹ * F.B (T*t) ω) ∂F.μ) = _
    simp_rw [mul_mul_mul_comm (T^H)⁻¹ _ (T^H)⁻¹]
    rw [integral_const_mul,F.second _ _ (mul_nonneg hT.le s.2.1) (mul_nonneg hT.le t.2.1),
      block_second]
    unfold fractionalCov
    rw [← mul_sub, abs_mul,abs_of_pos hT, Real.mul_rpow hT.le s.2.1,
      Real.mul_rpow hT.le t.2.1,Real.mul_rpow hT.le (abs_nonneg _),
      show T^(2*H) = (T^H)^2 by rw [two_mul,Real.rpow_add hT,pow_two]]
    have hp := Real.rpow_pos_of_pos hT H
    field_simp

theorem survival_at_inverse {x : ℝ} (hx : 0 < x) :
    survival F x = Moving.continuousProb F (fun _ ↦ 0) x⁻¹ := by
  have hp := Real.rpow_pos_of_pos (inv_pos.mpr hx) H
  have hm : Measurable (fun ω ↦ (x⁻¹^H)⁻¹ • F.block x⁻¹ ω) :=
    (F.block_measurable x⁻¹).const_smul (x⁻¹^H)⁻¹
  rw [survival,← map_measureReal_apply (F.block_measurable 1) (measurable_weakBelow x),
    ← normalized_block_law F (inv_pos.mpr hx),map_measureReal_apply hm (measurable_weakBelow x)]
  apply congrArg F.μ.real
  ext ω
  change (∀ z : I, x ≤ (z:ℝ) → (x⁻¹^H)⁻¹ * F.B (x⁻¹*z) ω ≤ 0) ↔
    ∀ t ∈ Icc 1 x⁻¹, F.B t ω ≤ 0
  have he (v : ℝ) : (x⁻¹^H)⁻¹ * v ≤ 0 ↔ v ≤ 0 := by
    simpa only [mul_zero] using
      (show (x⁻¹^H)⁻¹*v ≤ (x⁻¹^H)⁻¹*0 ↔ v ≤ 0 from mul_le_mul_iff_right₀ (inv_pos.mpr hp))
  simp_rw [he]
  constructor
  · intro h t ht
    let z : I := ⟨x*t, mul_nonneg hx.le (zero_le_one.trans ht.1),
      (mul_le_mul_of_nonneg_left ht.2 hx.le).trans_eq (mul_inv_cancel₀ hx.ne')⟩
    have hu := h z (le_mul_of_one_le_right hx.le ht.1)
    rwa [show x⁻¹*(z:ℝ) = t from inv_mul_cancel_left₀ hx.ne' t] at hu
  · intro h z hz
    exact h _ ⟨(inv_mul_cancel₀ hx.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left hz (inv_pos.mpr hx).le),
      mul_le_of_le_one_right (inv_pos.mpr hx).le z.2.2⟩

#print axioms normalized_block_law
#print axioms survival_at_inverse
end
end KiwiLean.P4e
