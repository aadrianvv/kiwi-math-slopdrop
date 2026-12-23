import KiwiLean.S0002.RadialPullback
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! A constant-round-speed AC sphere loop is itself Lipschitz. The
proof uses the actual a.e. derivative, not a regularity assumption. -/
namespace KiwiLean.S0002.Pullback
open Real Set Filter MeasureTheory
open scoped NNReal Interval
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem round_loop_lipschitz (c : RoundSpeedLoop E) :
    LipschitzOnWith (⟨c.speed,c.pos.le⟩ : ℝ≥0) c.curve (Icc 0 (2*π)) := by
  let K : ℝ≥0 := ⟨c.speed,c.pos.le⟩
  change LipschitzOnWith K c.curve (Icc 0 (2*π))
  have chord {a b : ℝ} (ha : a∈Icc 0 (2*π)) (hb : b∈Icc 0 (2*π)) (hab : a≤b) :
      dist (c.curve b) (c.curve a) ≤ c.speed*(b-a) := by
    obtain ⟨L,hL,eqL⟩ := exists_dual_vector'' ℝ (c.curve b-c.curve a)
    have ca : AbsolutelyContinuousOnInterval c.curve a b := c.ac.mono (by
      rw [uIcc_of_le hab,uIcc_of_le (by positivity : 0≤2*π)]
      exact Icc_subset_Icc ha.1 hb.2)
    have acL := L.lipschitzWith.comp_absolutelyContinuousOnInterval ca
    have bound : deriv (L ∘ c.curve) ≤ᵐ[volume.restrict (Icc a b)] fun _ ↦ c.speed := by
      rw [←restrict_Ioo_eq_restrict_Icc]
      have sub : Ioo a b ⊆ Ioc 0 (2*π) := fun x hx ↦ ⟨ha.1.trans_lt hx.1,hx.2.le.trans hb.2⟩
      filter_upwards [ae_restrict_of_ae_restrict_of_subset sub c.speed_ae] with t ht
      have nz : deriv c.curve t≠0 := by intro h; rw [h,norm_zero] at ht; exact c.pos.ne ht
      have D := (differentiableAt_of_deriv_ne_zero nz).hasDerivAt
      rw [(L.hasFDerivAt.comp_hasDerivAt _ D).deriv]
      calc _ ≤ ‖L (deriv c.curve t)‖ := le_abs_self _
           _ ≤ ‖L‖*‖deriv c.curve t‖ := L.le_opNorm _
           _ ≤ c.speed := by rw [ht]; simpa using mul_le_mul_of_nonneg_right hL c.pos.le
    change L (c.curve b-c.curve a)=‖c.curve b-c.curve a‖ at eqL
    rw [dist_eq_norm,←eqL,map_sub]
    change (L ∘ c.curve) b-(L ∘ c.curve) a ≤ _
    have eq : (∫ _t in a..b,c.speed)=c.speed*(b-a) := by rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]
    rw [←acL.integral_deriv_eq_sub,←eq]
    exact intervalIntegral.integral_mono_ae_restrict hab acL.intervalIntegrable_deriv intervalIntegrable_const bound
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rcases le_total x y with h|h
  · rw [dist_comm,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]; exact chord hx hy h
  · rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]; exact chord hy hx h

#print axioms round_loop_lipschitz
end
end KiwiLean.S0002.Pullback
