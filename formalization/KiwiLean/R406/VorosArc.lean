import KiwiLean.R406.VorosSeed
import KiwiLean.R406.RayOrders

/-! The continuous phase on an arbitrary lower ray with angle between zero and pi. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Voros


def arc (θ v : ℝ) := arctan ((v - cos θ) / sin θ) + arctan (cos θ / sin θ)

theorem arc_zero (θ : ℝ) : arc θ 0 = 0 := by simp [arc,neg_div,arctan_neg]

variable {θ : ℝ} (p : 0 < sin θ)
include p

theorem arc_strict : StrictMono (arc θ) := fun _ _ h => add_lt_add_left
  (arctan_strictMono (div_lt_div_of_pos_right (sub_lt_sub_right h _) p)) _

omit p in
theorem arc_floor (θ v : ℝ) : sin θ ^ 2 ≤ 1 - 2 * cos θ * v + v^2 := by
  nlinarith [sin_sq_add_cos_sq θ,sq_nonneg (v - cos θ)]

theorem arc_pos (v : ℝ) : 0 < 1 - 2 * cos θ * v + v^2 :=
  (sq_pos_of_pos p).trans_le (arc_floor θ _)

theorem arc_deriv (v : ℝ) :
    HasDerivAt (arc θ) (sin θ / (1 - 2 * cos θ * v + v^2)) v := by
  have H := ((((hasDerivAt_id' v).sub_const (cos θ)).div_const (sin θ)).arctan).add_const
    (arctan (cos θ / sin θ))
  have q := arc_pos p v
  have E : 1 / (1 + ((v - cos θ) / sin θ) ^ 2) * (1 / sin θ) =
      sin θ / (1 - 2 * cos θ * v + v^2) := by
    have q' : 0 < 1 - v * cos θ * 2 + v^2 := by linarith
    field_simp
    nlinarith [sin_sq_add_cos_sq θ]
  rw [E] at H
  exact H

theorem arc_half : arc θ 1 < π/2 := by
  have b : cos θ < 1 := by nlinarith [sin_sq_add_cos_sq θ]
  have h : (1-cos θ)/sin θ * (cos θ/sin θ) < 1 := by
    rw [div_mul_div_comm,div_lt_iff₀ (mul_pos p p)]
    nlinarith [sin_sq_add_cos_sq θ]
  rw [arc,arctan_add h]
  exact arctan_lt_pi_div_two _

theorem arc_norm (v : ℝ) : ‖arc θ v‖ ≤ (1/sin θ) * |v| := by
  have H (x : ℝ) (_ : x ∈ (univ : Set ℝ)) : ‖deriv (arc θ) x‖ ≤ 1/sin θ := by
    rw [(arc_deriv p x).deriv,norm_eq_abs,abs_of_pos (div_pos p (arc_pos p _))]
    rw [div_le_div_iff₀ (arc_pos p _) p]
    simpa [sq] using arc_floor θ x
  have B := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (arc_deriv p x).differentiableAt) H (mem_univ 0) (mem_univ v)
  simpa only [arc_zero,sub_zero,norm_eq_abs] using B

end Voros
end KiwiLean.R406
