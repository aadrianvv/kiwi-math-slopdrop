import KiwiLean.S0002.PhysicalVariation

/-! Scale back from the optimizer's normal-profile variable η to the *actual*
signed normal displacement c of a competitor.  There is no smallness or
finite-harmonic condition on c. -/
namespace KiwiLean.S0002.PhysicalFourier
noncomputable section
open Real MeasureTheory Jacobi Spectral
open scoped Interval
theorem physical_scaled_lower (e g n : Vec) {ε : ℝ} (he : ε≠0) (c : ℝ→ℝ)
    (hc : AbsolutelyContinuousOnInterval c 0 period) (hd : MemLp (deriv c) 2 dμ)
    (ho : Function.Antiperiodic c π) :
    ε^2*(π*qStar e g n) ≤ ε^2*Q (physicalF e g)+
        action (fun t ↦ ε*forcing (physicalA e g n) t) c (deriv c) := by
  let η (t : ℝ) := ε⁻¹*c t
  have ha : AbsolutelyContinuousOnInterval η 0 period := hc.const_mul ε⁻¹
  have d : deriv η=fun t ↦ ε⁻¹*deriv c t := deriv_const_mul_field' ε⁻¹
  have hD : MemLp (deriv η) 2 dμ := d ▸ hd.const_mul ε⁻¹
  have odd : Function.Antiperiodic η π := fun t ↦ by dsimp [η];rw [ho,mul_neg]
  have H := mul_le_mul_of_nonneg_left (actual_second_variation_lower e g n η ha hD odd) (sq_nonneg ε)
  rw [mul_add] at H
  apply H.trans_eq;congr 1
  unfold action
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  rw [d];dsimp [η];field_simp;ring

#print axioms physical_scaled_lower
end
end KiwiLean.S0002.PhysicalFourier
