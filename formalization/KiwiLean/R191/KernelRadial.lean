import KiwiLean.R191.PolarSupport
import KiwiLean.R192.HomogeneousClosedVolume
import Mathlib.Tactic.Ring

/-! # R191 §2: evaluating the actual common-cap kernel by radial integration

The integral is extended nonnegative. It need not be finite at boundary
pairs. The factor `d! / 2^d` follows from the R192 radial formula with
degree one and a level set of radius one half.
-/
set_option autoImplicit false

open MeasureTheory Set Module
open scoped ENNReal InnerProductSpace Pointwise

noncomputable section
namespace KiwiLean.R191

variable {d : ℕ} {D K : Set (Ambient d)}

/-- The nonnegative kernel in (4), before any assertion of finiteness. -/
def capKernel (K : Set (Ambient d)) (x y : Ambient d) : ℝ≥0∞ :=
  ∫⁻ ξ : Ambient d, ENNReal.ofReal (Real.exp (⟪x + y, ξ⟫_ℝ - 2 * support K ξ))

theorem measurable_capKernel (hK : IsCompact K) :
    Measurable (fun p : Ambient d × Ambient d => capKernel K p.1 p.2) := by
  have hc : Continuous (fun p : (Ambient d × Ambient d) × Ambient d =>
      Real.exp (⟪p.1.1 + p.1.2, p.2⟫_ℝ - 2 * support K p.2)) :=
    (((continuous_fst.fst.add continuous_fst.snd).inner continuous_snd).sub
      (continuous_const.mul ((continuous_support hK).comp continuous_snd))).rexp
  exact (ENNReal.measurable_ofReal.comp hc.measurable).lintegral_prod_right'

private theorem half_polar (hD : IsCompact D) (hne : D.Nonempty) :
    {ξ | 2 * support D ξ ≤ 1} = (2 : ℝ)⁻¹ • polar D := by
  rw [polar_eq_sublevel hD hne]
  ext ξ
  constructor
  · intro h
    refine ⟨(2 : ℝ) • ξ, ?_, by simp [smul_smul]⟩
    change support D ((2 : ℝ) • ξ) ≤ 1
    rwa [support_smul hD hne (by norm_num : (0 : ℝ) ≤ 2)]
  · rintro ⟨w, hw, rfl⟩
    change 2 * support D ((2 : ℝ)⁻¹ • w) ≤ 1
    rw [support_smul hD hne (by norm_num : (0 : ℝ) ≤ 2⁻¹), ← mul_assoc,
      mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]
    exact hw

theorem lintegral_exp_neg_two_support (hD : IsCompact D) (h0 : (0 : Ambient d) ∈ D) :
    (∫⁻ ξ : Ambient d, ENNReal.ofReal (Real.exp (-(2 * support D ξ)))) =
      (d.factorial : ℝ≥0∞) / 2 ^ d * volume (polar D) := by
  let F : Ambient d → ℝ := fun ξ => 2 * support D ξ
  have hm : Measurable F := (continuous_const.mul (continuous_support hD)).measurable
  have hnn (ξ : Ambient d) : 0 ≤ F ξ := by
    have hu := inner_le_support hD h0 ξ
    rw [inner_zero_left] at hu
    exact mul_nonneg (by norm_num) hu
  have hom (c : ℝ) (ξ : Ambient d) (hc : 0 < c) : F (c • ξ) = c ^ (1 : ℝ) * F ξ := by
    dsimp only [F]
    rw [support_smul hD ⟨_, h0⟩ hc.le, Real.rpow_one, mul_left_comm]
  have radial := R192.HomogeneousVolumeIntegral.lintegral_exp_neg_homogeneous
    (by norm_num : (0 : ℝ) < 1) F hm hnn hom
  rw [← R192.HomogeneousClosedVolume.volume_closed_eq_strict (by norm_num : (0 : ℝ) < 1) F hom]
    at radial
  have dim : finrank ℝ (Ambient d) = d := by simp [Ambient]
  rw [dim, div_one, add_comm, Real.Gamma_nat_eq_factorial, ENNReal.ofReal_natCast] at radial
  refine radial.trans ?_
  dsimp only [F]
  rw [half_polar hD ⟨_, h0⟩, Measure.addHaar_smul_of_nonneg volume
      (by norm_num : (0 : ℝ) ≤ 2⁻¹), dim, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, ← ENNReal.inv_pow, div_eq_mul_inv,
    mul_assoc]

/-- Equality in (5), even when the polar has infinite volume. -/
theorem capKernel_eq_polar (hK : IsCompact K) {x y : Ambient d}
    (hz : midpoint ℝ x y ∈ K) :
    capKernel K x y = (d.factorial : ℝ≥0∞) / 2 ^ d *
      volume (polar (centered K (midpoint ℝ x y))) := by
  let z := midpoint ℝ x y
  have h0 : (0 : Ambient d) ∈ centered K z := by simpa [centered, z] using hz
  rw [← lintegral_exp_neg_two_support (isCompact_centered hK z) h0]
  apply lintegral_congr
  intro ξ
  have hh : ⟪x + y, ξ⟫_ℝ = ⟪z, ξ⟫_ℝ + ⟪z, ξ⟫_ℝ := by
    rw [← inner_add_left, show z + z = x + y from midpoint_add_self ℝ x y]
  rw [support_centered hK ⟨_, hz⟩, hh,
    show ⟪z, ξ⟫_ℝ + ⟪z, ξ⟫_ℝ - 2 * support K ξ = -(2 * (support K ξ - ⟪z, ξ⟫_ℝ)) by ring]

end KiwiLean.R191
end
