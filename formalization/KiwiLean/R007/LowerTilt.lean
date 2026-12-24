import KiwiLean.R007.StationaryUpper

/-! # A positive barrier for the stationary lower bound -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real Gaussian KiwiLean.P4a.Isonormal
open scoped ENNReal NNReal Classical Topology RealInnerProductSpace MeasureTheory ProbabilityTheory

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}

theorem positive_tilt (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {r : ℝ} (hr : 1 < r) :
    ∃ B : ℝ, 0 < B ∧ ∀ a T δ : ℝ, 0 ≤ a → 0 ≤ T → δ ≤ envelope (a+T) →
      P.real (freeGrid J T) ≤ B*(P.real (softInterval J a T (-δ)))^(1-1/r) := by
  let _ : IsProbabilityMeasure P := (law 0).hasGaussianLaw.isProbabilityMeasure
  let v : Driving := ‖direction‖⁻¹ • (-direction)
  have hv : ‖v‖ = 1 := by
    simpa [v] using (norm_smul_inv_norm (𝕜:=ℝ) (neg_ne_zero.mpr direction_ne))
  obtain ⟨B,hB,h⟩ := tilt_tests law hv ‖direction‖ r hr
  refine ⟨B,hB,fun a T δ ha ht hd => ?_⟩
  obtain ⟨Ω',m,Q,p,I,law'⟩ := exists_family KiwiLean.P4a.Driving
  rw [←Rate.same_free law,exact_interval law law',←exact_interval law law' a]
  apply le_trans _ (h (tests a T) (fun _ => -δ))
  refine measureReal_mono ?_
  intro ω hω i
  have hm := KiwiLean.P4a.grid_mem ht i
  rw [show ‖direction‖ * ⟪tests a T i,v⟫ = ⟪load (a+KiwiLean.P4a.grid T i),direction⟫ by
    unfold tests v
    rw [real_inner_smul_right,inner_neg_left,inner_neg_right,neg_neg,
      ←mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr direction_ne),one_mul]]
  have hh := hd.trans (direction_bound (add_nonneg ha hm.1) (add_le_add le_rfl hm.2))
  linarith only [hω i,hh]

theorem positive_price (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {θ D E : ℝ} (hθ : 0 < θ) (hD : 0 < D) (pref : StationaryPrefactor θ D) (he : θ < E) :
    ∀ᶠ T : ℝ in atTop, ∀ a δ : ℝ, 0 ≤ a → δ ≤ envelope (a+T) →
      exp (-(E*T)) ≤ P.real (softInterval J a T (-δ)) := by
  let r := E/(E-θ)+1
  have hp := sub_pos.mpr he
  have he' := hθ.trans he
  have hr : 1 < r := by unfold r; linarith [div_pos he' hp]
  have hr' : 0 < r := by linarith
  have h1 : E/r < E-θ := by
    rw [div_lt_iff₀ hr']
    unfold r
    rw [mul_add,mul_div_cancel₀ _ hp.ne']
    linarith
  have hu : 0 ≤ 1 - 1/r := sub_nonneg.mpr ((div_le_iff₀ hr').mpr (by linarith))
  have hk : 0 < E*(1-1/r)-θ := by rw [mul_sub,mul_one,mul_one_div]; linarith
  obtain ⟨B,hB,h⟩ := positive_tilt law hr
  have hl := (Rate.exp_decay hk).const_mul B
  rw [mul_zero] at hl
  filter_upwards [eventually_ge_atTop (0:ℝ), ((pref law).1).eventually
    (lt_mem_nhds (by linarith : D/2 < D)), hl.eventually (gt_mem_nhds
      (by linarith : 0 < D/2))] with T ht hlow hhi
  intro a δ ha hd
  by_contra! hsmall
  have hb := (h a T δ ha ht hd).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow measureReal_nonneg hsmall.le hu) hB.le)
  have hx := mul_le_mul_of_nonneg_left hb (exp_pos (θ*T)).le
  rw [mul_left_comm _ B,←exp_mul,←exp_add,
    show θ*T + -(E*T)*(1-1/r) = -(E*(1-1/r)-θ)*T by ring] at hx
  exact hlow.not_ge (hx.trans hhi.le)

#print axioms positive_price
end KiwiLean.R007.Switch.Low
