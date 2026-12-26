import KiwiLean.R406.BroadCylinder
import KiwiLean.R406.BroadPower

/-! The fundamental mode has order at most three halves, since the
next zero direction cannot lie inside the exterior sector. It cannot
continue harmonically across the cut, so its exterior sign is negative. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Scaling

namespace Transfer
namespace Across

variable {g : ℂ → ℂ} {a : ℝ} (S : Across g a)

def amplitude := (reflect S.P 0).re

lemma amplitude_eq : S.amplitude = 2*(S.P 0).re := by
  rw [amplitude,reflect_re,map_zero,two_mul]

lemma amplitude_ne : S.amplitude ≠ 0 := by
  rw [S.amplitude_eq]
  exact mul_ne_zero (by norm_num) (S.no_zero (by simp [strip,pi_pos])
    (by simpa using S.angle.gap_pos.ne))

def pure (S : Across g a) (z : ℂ) :=
  (S.amplitude:ℂ) * Complex.exp (sectorOrder a * z)

lemma pure_re (z : ℂ) :
    (S.pure z).re = S.amplitude * exp (sectorOrder a * z.re) * cos (sectorOrder a * z.im) := by
  rw [pure,Complex.re_ofReal_mul,Complex.exp_re,Complex.re_ofReal_mul,Complex.im_ofReal_mul,mul_assoc]

lemma exact_mode {z : ℂ} (hz : z ∈ strip π) : reflect S.P z = S.pure z := by
  have H := S.mode S.different
  have E := H.axis 0
  rw [Complex.ofReal_zero] at E
  rw [H.power z hz,E]
  rfl

lemma outside_ne {z : ℂ} (hz : z ∈ strip π) (ext : gap a < |z.im|) :
    (reflect S.P z).re ≠ 0 := by
  have E : gap a < |(conj z).im| := by rwa [Complex.conj_im,abs_neg]
  have C := conj_mem hz
  rw [reflect_re]
  by_cases out : S.high
  · exact (add_pos ((S.sign hz ext).mpr out) ((S.sign C E).mpr out)).ne'
  have X : (S.P z).re < 0 :=
    (le_of_not_gt (fun h => out ((S.sign hz ext).mp h))).lt_of_ne (S.no_zero hz ext.ne')
  have Y : (S.P (conj z)).re < 0 :=
    (le_of_not_gt (fun h => out ((S.sign C E).mp h))).lt_of_ne (S.no_zero C E.ne')
  exact (add_neg X Y).ne

include S
lemma rate_gap : sectorOrder a * gap a = π/2 := by
  have p := S.angle.gap_pos
  unfold sectorOrder
  field_simp

lemma rate_high : sectorOrder a ≤ 3/2 := by
  have gp := S.angle.gap_pos
  have K : π ≤ 3*gap a := by
    by_contra! h
    let z := slide (3*gap a) 0
    have e : z.im = 3*gap a := by simp [z,slide_im]
    have b : |z.im| = 3*gap a := by rw [e,abs_of_pos (by positivity)]
    have hz : z ∈ strip π := b.trans_lt h
    have X := S.outside_ne hz (by rw [b];linarith)
    rw [S.exact_mode hz,S.pure_re,e,
      show sectorOrder a * (3*gap a) = π + π/2 by linarith [S.rate_gap],
      cos_add,cos_pi_div_two,sin_pi] at X
    exact X (by ring)
  rw [sectorOrder,div_le_iff₀ (by positivity : 0 < 2 * gap a)]
  linarith

lemma other_lift (out : S.high) (z : ℂ) (hz : z ∈ strip (π/2)) :
    (reflect S.Q z).re = (S.pure (slide π z)).re := by
  let G (z : ℂ) := reflect S.Q z - S.pure (slide π z)
  have D : DifferentiableOn ℂ G (strip (π/2)) :=
    (reflect_diff S.other).sub (differentiableOn_const _ |>.mul
      ((differentiableOn_const _ |>.mul (slide_diff _).differentiableOn).cexp))
  have E : ∀ᶠ w in 𝓝 (slide (-π/4) 0), (G w).re = 0 := by
    filter_upwards [(lower_open _).eventually_mem cut_point] with w hw
    unfold G
    rw [Complex.sub_re,S.edge_link out hw,S.exact_mode (cut_in hw).1,sub_self]
  have H := const_of_real (strip_open _) (strip_convex _) D cut_point.1 E z hz
  have K := (congrArg Complex.re H).trans E.self_of_nhds
  unfold G at K
  rwa [Complex.sub_re,sub_eq_zero] at K

lemma negative : ¬ S.high := by
  intro out
  let z := slide (gap a) 0
  have Z : z ∈ strip (π/2) := by
    change |(slide (gap a) 0).im| < π/2
    rw [slide_im,Complex.zero_im,zero_add,abs_of_pos S.angle.gap_pos]
    exact S.angle.gap_small
  have E := S.other_lift out _ (half_conj Z)
  rw [reflect_symm,Complex.conj_re,S.other_lift out z Z,S.pure_re,S.pure_re] at E
  have e : z.im = gap a := by simp [z,slide_im]
  have h : (slide π z).re = (slide π (conj z)).re := by simp [slide]
  rw [h,slide_im π z,slide_im π (conj z),Complex.conj_im,e] at E
  have K := mul_left_cancel₀ (mul_ne_zero S.amplitude_ne (exp_pos _).ne') E
  rw [show sectorOrder a * (gap a + π) = sectorOrder a * π + π/2 by linarith [S.rate_gap],
      show sectorOrder a * (-gap a + π) = sectorOrder a * π - π/2 by linarith [S.rate_gap],
      cos_add_pi_div_two,cos_sub_pi_div_two] at K
  have T : 0 < sin (sectorOrder a * π - π) := by
    apply sin_pos_of_pos_of_lt_pi <;> nlinarith [S.angle.rate,S.rate_high,pi_pos]
  rw [sin_sub,sin_pi,cos_pi] at T
  linarith

lemma amplitude_pos : 0 < S.amplitude := by
  rw [S.amplitude_eq]
  exact mul_pos (by norm_num) (S.one_large.resolve_right S.negative)

end Across
end Transfer
end KiwiLean.R406
