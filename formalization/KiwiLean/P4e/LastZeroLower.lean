import KiwiLean.P4a.MovingPhysical
import KiwiLean.P4e.LastZeroScaling

/-! P4e §2. Use the zero moving boundary on the physical interval
[1, 1/x]. The prefactor is positive by the uniform tilt comparison
in P4a. No endpoint persistence estimate is assumed. -/
namespace KiwiLean.P4e
open Filter Set ProbabilityTheory MeasureTheory KiwiLean.P4b KiwiLean.P4a
open scoped Topology
noncomputable section

theorem RelativePower.approx {f : ℝ → ℝ} {a D δ : ℝ}
    (h : RelativePower f a D δ) (hD : 0 < D) : PowerApprox f a D δ := by
  obtain ⟨K,hK,h⟩ := h
  refine ⟨K*D,mul_pos hK hD,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with x hx hx'
  have hu : 0 < x := hx'
  have hv : 0 < D*x^a := by positivity
  rw [div_sub_one hv.ne', abs_div, abs_of_pos hv, div_le_iff₀ hv] at hx
  exact hx.trans (le_of_eq (by ring))

theorem PowerApprox.tendsto_zero {f : ℝ → ℝ} {a D δ : ℝ}
    (h : PowerApprox f a D δ) (ha : 0 < a) (hd : 0 < δ) :
    Tendsto f (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K,_,hk⟩ := h
  have hp (p : ℝ) (hp : 0 < p) : Tendsto (fun x : ℝ ↦ x^p) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne'] using
      (Real.continuous_rpow_const hp.le).continuousWithinAt
        (x := (0:ℝ)) (s := Set.Ioi 0) |>.tendsto
  have hl := ((hp a ha).const_mul K).mul (hp δ hd)
  rw [mul_zero] at hl
  have hq : Tendsto (fun x ↦ f x-D*x^a) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.norm_eq_abs] using
      squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) hk hl
  simpa only [mul_zero,add_zero,sub_add_cancel] using hq.add ((hp a ha).const_mul D)

variable {H : ℝ} (F : FBM H)

theorem before_power (hH : 0 < H) (hH' : H < 1) :
    ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧ δ ≤ 1 ∧ RelativePower (before F) (1-H) D δ := by
  obtain ⟨D,δ,hD,hδ,he⟩ := Moving.continuous_power_saving F hH hH'
    (C := 0) le_rfl (ε := 1) zero_lt_one (fun _ ↦ 0) (by simp)
  obtain ⟨K,hK,hk⟩ := he.exists_pos
  refine ⟨2*D,min δ 1,by positivity,by positivity,min_le_right _ _,K,hK,?_⟩
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually hk.bound,
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with x hx hx₀ hx₁
  have hp : 0 < x := hx₀
  have hu : x ≤ 1 := (show x < 1 from hx₁).le
  have hw (p : ℝ) : x⁻¹ ^ (-p) = x^p := by
    rw [Real.rpow_neg_eq_inv_rpow,inv_inv]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hw, hw, abs_of_pos (Real.rpow_pos_of_pos hp δ)] at hx
  rw [before_eq_twice F hH hp hu, survival_at_inverse F hp, mul_assoc (2:ℝ) D,
    mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact hx.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hp hu (min_le_left _ _)) hK.le)

theorem last_zero_lower_endpoint (hH : 0 < H) (hH' : H < 1) :
    ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧
      RelativePower (before F) (1-H) D δ ∧
      RelativePower (zeroDensity F) (-H) ((1-H)*D) (δ/2) := by
  obtain ⟨D,δ,hD,hd,hd',hq⟩ := before_power F hH hH'
  exact ⟨D,δ,hD,hd,hq,last_zero_density_at_zero F hH hH' hD hd hd' (hq.approx hD)⟩

#print axioms before_power
#print axioms last_zero_lower_endpoint
end
end KiwiLean.P4e
