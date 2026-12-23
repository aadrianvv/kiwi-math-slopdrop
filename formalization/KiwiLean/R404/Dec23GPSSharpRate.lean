import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! A positive sharp four-arm asymptotic supplies both the eventually
positive physical clock and the infinitesimal rate needed by the genuine
Poisson marking transfer. No value at a coarse mesh is prescribed. -/
noncomputable section
open Real Filter
open scoped Topology
namespace KiwiLean.R404.GPSPoisson

theorem sharp_rate {f : ℝ → ℝ} {a : ℝ} (ha : 0<a)
    (sharp : Tendsto (fun R : ℝ => f R*R^(5/4:ℝ)) atTop (𝓝 a)) :
    (∀ᶠ R : ℝ in atTop, 0<(R^2*f R)⁻¹) ∧ Tendsto (fun R : ℝ => (R^2*f R)⁻¹) atTop (𝓝 0) := by
  have P := sharp.pos_mul_atTop ha (tendsto_rpow_atTop (show (0:ℝ)<3/4 by norm_num))
  have D : Tendsto (fun R : ℝ => R^2*f R) atTop atTop := by
    refine P.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x xp
    rw [mul_assoc,← Real.rpow_add xp]
    norm_num [mul_comm]
  exact ⟨(D.eventually (eventually_gt_atTop (0:ℝ))).mono (fun x hx => inv_pos.mpr hx),
    tendsto_inv_atTop_zero.comp D⟩

#print axioms sharp_rate
end KiwiLean.R404.GPSPoisson
