import Mathlib.Analysis.InnerProductSpace.Calculus
import KiwiLean.R404.DriveClip

/-! The radial velocity points outward even after truncation. Thus the
backward solution stays within the modulus of its terminal value. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
open scoped RealInnerProductSpace ComplexConjugate

theorem radial_nonneg (a : ℝ) {z : ℂ} (hz : ‖z‖ < 1) : 0 ≤ (radial a z).re := by
  have unit : ray a ∈ sphere (0:ℂ) 1 := by rw [mem_sphere,dist_zero_right,ray_unit]
  apply le_trans _ (le_re_herglotzRieszKernel unit (mem_ball_zero_iff.mpr hz))
  rw [sub_zero]
  exact div_nonneg (sub_nonneg.mpr hz.le) (by positivity)

theorem outward {r : ℝ} (rp : 0 < r) (rs : r < 1) (a : ℝ) (z : ℂ) :
    0 ≤ ⟪z,velocity a (clip r z)⟫ := by
  have eq : velocity a (clip r z) * conj z =
      ((r/scale r z : ℝ):ℂ) * (z*conj z) * radial a (clip r z) := by
    unfold velocity clip
    ring
  rw [Complex.inner,eq,Complex.mul_conj,← Complex.ofReal_mul,Complex.re_ofReal_mul]
  exact mul_nonneg (mul_nonneg (div_nonneg rp.le (scale_pos rp _).le) (Complex.normSq_nonneg _))
    (radial_nonneg _ ((clip_le rp _).trans_lt rs))

theorem reverse_control {r T : ℝ} {a : ℝ → ℝ} {x : ℝ → ℂ}
    (rp : 0 < r) (rs : r < 1)
    (der : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (velocity (a t) (clip r (x t))) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, ‖x t‖ ≤ ‖x T‖ := by
  let g := fun t => 2 * ⟪x t,velocity (a t) (clip r (x t))⟫
  have m : MonotoneOn (fun t => ‖x t‖^2) (Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f':=g) (convex_Icc 0 T)
      (fun t ht => (der t ht).norm_sq.continuousWithinAt)
      (fun t ht => (der t (interior_subset ht)).norm_sq.mono interior_subset)
      (fun _ _ => mul_nonneg (by norm_num) (outward rp rs _ _))
  intro t ht
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (m ht (right_mem_Icc.mpr (ht.1.trans ht.2)) ht.2)

#print axioms reverse_control

end
end KiwiLean.R404.Triangular.Drive
