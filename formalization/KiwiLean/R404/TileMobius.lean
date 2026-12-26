import KiwiLean.R404.TileCandidate
import KiwiLean.R398.PeelSquareSchwarz

/-! Disk automorphisms for the extremal argument, including
the derivatives at zero and at the point sent to zero. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
open KiwiLean.R404.Triangular Set Filter Metric SC.Grid
open scoped Topology Classical

namespace Mapping

open scoped ComplexConjugate
variable {U : Set ℂ} {f g : ℂ → ℂ} {a z : ℂ}

theorem IntoDisk.compose (h : IntoDisk U f) (j : IntoDisk (ball 0 1) g) (op : IsOpen U) :
    IntoDisk U (g ∘ f) := by
  refine ⟨j.diff.comp h.diff h.into,j.into.comp h.into,j.inj.comp h.inj h.into,?_⟩
  intro z hz
  rw [deriv_comp _ (j.diff.differentiableAt (isOpen_ball.mem_nhds (h.into hz)))
    (h.diff.differentiableAt (op.mem_nhds hz))]
  exact mul_ne_zero (j.regular _ (h.into hz)) (h.regular _ hz)

def mob (a z : ℂ) := (z-a)/(1-conj a*z)

theorem mob_denom (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : 1-conj a*z ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt (Banks.mobius_denom ha hz))

theorem mob_diff (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    HasDerivAt (mob a) ((1-conj a*a)/(1-conj a*z)^2) z := by
  have d := hasDerivAt_id' z
  exact ((d.sub_const a).div ((d.const_mul (conj a)).const_sub 1)
    (mob_denom ha hz)).congr_deriv (by ring)

theorem mob_into (ha : ‖a‖ < 1) : IntoDisk (ball 0 1) (mob a) := by
  refine ⟨fun _ h => (mob_diff ha (mem_ball_zero_iff.mp h)).differentiableAt.differentiableWithinAt,
    ?_,?_,?_⟩
  · intro z hz
    have d := Banks.mobius_denom ha (mem_ball_zero_iff.mp hz)
    rw [mem_ball_zero_iff,mob,norm_div,div_lt_one ((norm_nonneg _).trans_lt d)]
    exact d
  · intro x hx y hy e
    have h := (div_eq_div_iff (mob_denom ha (mem_ball_zero_iff.mp hx))
      (mob_denom ha (mem_ball_zero_iff.mp hy))).mp e
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (x-y)*(1-conj a*a)=0 by linear_combination h)).resolve_right
    exact mob_denom ha ha
  intro z hz
  rw [(mob_diff ha (mem_ball_zero_iff.mp hz)).deriv]
  exact div_ne_zero (mob_denom ha ha) (pow_ne_zero _ (mob_denom ha (mem_ball_zero_iff.mp hz)))

theorem mob_self (a : ℂ) : mob a a = 0 := by simp [mob]

theorem mob_norm (ha : ‖a‖ < 1) : ‖1-conj a*a‖ = 1 - ‖a‖^2 := by
  rw [mul_comm (conj a),Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by nlinarith only [ha,norm_nonneg a])]

theorem mob_origin (ha : ‖a‖ < 1) : ‖deriv (mob a) 0‖ = 1 - ‖a‖^2 := by
  rw [(mob_diff ha (show ‖(0:ℂ)‖ < 1 by simp)).deriv,mul_zero,sub_zero,one_pow,div_one,mob_norm ha]

theorem mob_at (ha : ‖a‖ < 1) : ‖deriv (mob a) a‖ = (1 - ‖a‖^2)⁻¹ := by
  rw [(mob_diff ha ha).deriv,norm_div,norm_pow,mob_norm ha]
  have pos := (norm_pos_iff.mpr (mob_denom ha ha))
  rw [mob_norm ha] at pos
  field_simp

#print axioms mob_into
#print axioms mob_at

end Mapping

end KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
