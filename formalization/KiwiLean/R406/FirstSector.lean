import KiwiLean.R406.AngleBasics
import KiwiLean.R406.SectorImprove

/-! The first continuant excludes the nonreal case and the upper portion
of the angular interval. The estimate uses its square to allow odd
multiplicity at the origin in the real case. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open OpenGap

structure ScaledIndicator (L : ℝ → ℝ) (a c : ℝ) (f : ℂ → ℂ) : Prop where
  up : ∀ t : ℝ, |t| ≤ π → Upper L (fun r => f (ray t r)) (c * profile a t)
  down : ∀ t : ℝ, |t| < π → Lower L (fun r => f (ray t r)) (c * profile a t)

structure FirstSector (a d : ℝ) (L : ℝ → ℝ) (h C J : ℂ → ℂ) : Prop where
  angle : OpenGap a
  big : Tendsto L atTop atTop
  main : ScaledIndicator L a 1 h
  factor : ScaledIndicator L a (2*d/weight a) C
  entire : Differentiable ℂ J
  growth : OrderAtMost J (sectorOrder a)
  root : ∃ z, h z = 0
  identity : ∀ z, J z * C z = (h (rot a * z) * h (rot (-a) * z) - 1)^2

namespace FirstSector
variable {a d : ℝ} {L : ℝ → ℝ} {h C J : ℂ → ℂ} (S : FirstSector a d L h C J)
include S

theorem upper {t : ℝ} (ht : |t| ≤ gap a) :
    Upper L (fun r => J (ray t r)) (2 * (weight a - d / weight a) * profile a t) := by
  have B := abs_le.mp ht
  unfold gap at B
  have p := S.angle.pos
  have U := S.main.up (t+a) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have V := S.main.up (t+-a) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have M := ((U.mul V).sub_one S.big).square
  simp only [one_mul,profile_sum] at M
  have N : 0 ≤ profile a t := by
    apply cos_nonneg_of_neg_pi_div_two_le_of_le
    · linarith [S.angle.order_gap,
        mul_le_mul_of_nonneg_left (abs_le.mp ht).1 S.angle.order_pos.le]
    · linarith [S.angle.order_gap,
        mul_le_mul_of_nonneg_left (abs_le.mp ht).2 S.angle.order_pos.le]
  rw [max_eq_right (mul_nonneg S.angle.weight_pos.le N)] at M
  have K : Upper L (fun r => J (ray t r) * C (ray t r)) (2 * (weight a * profile a t)) := by
    simpa only [S.identity,rot_ray] using M
  have T := K.cancel (S.factor.down t (ht.trans_lt S.angle.gap_lt))
  convert T using 1
  ring

theorem lower {t : ℝ} (ht : |t| < gap a) :
    Lower L (fun r => J (ray t r)) (2 * (weight a - d / weight a) * profile a t) := by
  have B := abs_lt.mp ht
  unfold gap at B
  have p := S.angle.pos
  have U := S.main.down (t+a) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have V := S.main.down (t+-a) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have M := U.mul V
  simp only [one_mul,profile_sum] at M
  have K : Lower L (fun r => J (ray t r) * C (ray t r)) (2 * (weight a * profile a t)) := by
    simpa only [S.identity,rot_ray] using
      (M.sub_one S.big (mul_pos S.angle.weight_pos (S.angle.profile_pos ht))).square
  have T := K.cancel (S.factor.up t (ht.le.trans S.angle.gap_lt.le))
  convert T using 1
  ring

theorem angle_bound : d ≤ weight a ^ 2 := by
  by_contra! hbad
  have wp := S.angle.weight_pos
  have D (t : ℝ) (ht : |t| < gap a) : RayDecay J t := by
    apply (S.upper ht.le).tendsto_zero S.big
    have H := (lt_div_iff₀ wp).mpr (show weight a * weight a < d by linarith)
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr H))
      (S.angle.profile_pos ht)
  have p := pi_pos
  have lo := S.angle.gap_gt
  have small := mul_lt_mul_of_pos_right S.angle.order_lt p
  have e := three_rays_zero S.angle.order_pos pi_div_two_pos (by linarith)
    (by linarith) (by linarith) S.growth S.entire
    (D _ (by rw [abs_neg,abs_of_pos pi_div_two_pos]; exact lo))
    (D _ (by rw [abs_zero]; exact S.angle.gap_pos))
    (D _ (by rw [abs_of_pos pi_div_two_pos]; exact lo))
  obtain ⟨z,hz⟩ := S.root
  have Z := S.identity (rot (-a) * z)
  have E : rot a * rot (-a) = 1 := by rw [←rot_add,add_neg_cancel,rot_zero]
  rw [e,zero_mul,←mul_assoc,E,one_mul,hz] at Z
  norm_num at Z

theorem exclude_nonreal : d ≠ 2 := fun h =>
  S.angle.weight_sq.not_ge (h ▸ S.angle_bound)

end FirstSector
end KiwiLean.R406
