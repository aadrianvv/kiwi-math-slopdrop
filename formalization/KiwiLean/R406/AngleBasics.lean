import KiwiLean.R406.RayOrders

/-! Angular arithmetic in the open interval left by the existing ray bound.
The negative real axis of the original variable is the central direction. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

def gap (a : ℝ) := π - a
def sectorOrder (a : ℝ) := π / (2 * gap a)
def weight (a : ℝ) := 2 * cos (sectorOrder a * a)
def profile (a t : ℝ) := cos (sectorOrder a * t)

structure OpenGap (a : ℝ) : Prop where
  lo : π/3 < a
  hi : a < π/2

namespace OpenGap
variable {a : ℝ} (h : OpenGap a)
include h

lemma pos : 0 < a := by linarith [h.lo,pi_pos]
lemma gap_lt : gap a < π := by unfold gap; linarith [h.pos]
lemma gap_gt : π/2 < gap a := by unfold gap; linarith [h.hi]
lemma gap_pos : 0 < gap a := by linarith [h.gap_gt,pi_pos]
lemma lt_gap : a < gap a := h.hi.trans h.gap_gt

lemma order_pos : 0 < sectorOrder a :=
  div_pos pi_pos (mul_pos (by norm_num) h.gap_pos)

lemma order_lt : sectorOrder a < 1 := by
  apply (div_lt_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) h.gap_pos)).mpr
  linarith [h.gap_gt]

lemma order_gap : sectorOrder a * gap a = π/2 := by
  have p := h.gap_pos
  unfold sectorOrder
  field_simp

lemma gamma_lo : π/4 < sectorOrder a * a := by
  have H : gap a < 2*a := by unfold gap; linarith [h.lo]
  linarith [mul_lt_mul_of_pos_left H h.order_pos,h.order_gap]

lemma gamma_hi : sectorOrder a * a < π/2 :=
  (mul_lt_mul_of_pos_left h.lt_gap h.order_pos).trans_eq h.order_gap

lemma weight_pos : 0 < weight a := mul_pos (by norm_num)
  (cos_pos_of_mem_Ioo ⟨by linarith [h.gamma_lo,pi_pos], h.gamma_hi⟩)

lemma weight_sq : weight a ^ 2 < 2 := by
  have H := cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ π/2 by positivity)
    (show 2*(sectorOrder a*a) ≤ π by linarith [h.gamma_hi])
    (show π/2 < 2*(sectorOrder a*a) by linarith [h.gamma_lo])
  rw [cos_pi_div_two,cos_two_mul] at H
  unfold weight
  nlinarith

lemma angle_of_weight (e : weight a = 1) : a = α := by
  have eq : sectorOrder a * a = π/3 := by
    apply strictAntiOn_cos.injOn
    · exact ⟨by linarith [h.gamma_lo,pi_pos],by linarith [h.gamma_hi,pi_pos]⟩
    · exact ⟨by positivity,by linarith [pi_pos]⟩
    rw [cos_pi_div_three]
    unfold weight at e
    linarith
  have p := h.gap_pos
  unfold sectorOrder at eq
  field_simp at eq
  unfold α
  unfold gap at eq
  linarith

lemma profile_pos {t : ℝ} (ht : |t| < gap a) : 0 < profile a t := by
  apply cos_pos_of_mem_Ioo
  apply abs_lt.mp
  rw [abs_mul,abs_of_pos h.order_pos]
  exact (mul_lt_mul_of_pos_left ht h.order_pos).trans_eq h.order_gap

lemma profile_edge : profile a (gap a) = 0 := by
  rw [profile,h.order_gap,cos_pi_div_two]

omit h in
lemma profile_neg (a t : ℝ) : profile a (-t) = profile a t := by
  rw [profile,profile,mul_neg,cos_neg]

omit h in
lemma profile_sum (a t : ℝ) :
    profile a (t+a) + profile a (t+-a) = weight a * profile a t := by
  simp only [profile,weight,mul_add,mul_neg,cos_add,cos_neg,sin_neg]
  ring

lemma near_edge :
    ∃ t : ℝ, a < t ∧ t < gap a ∧ weight a - 1 / weight a < profile a t := by
  have c : Continuous (profile a) := continuous_cos.comp (continuous_const.mul continuous_id')
  have E : weight a - 1 / weight a < profile a a := by
    rw [sub_lt_comm,lt_div_iff₀ h.weight_pos]
    have J : weight a = 2 * profile a a := rfl
    rw [show profile a a = weight a / 2 by linarith]
    nlinarith [h.weight_sq]
  have V : Tendsto (profile a) (𝓝[>] a) (𝓝 (profile a a)) :=
    (c.tendsto a).mono_left nhdsWithin_le_nhds
  have S : ∀ᶠ t : ℝ in 𝓝[>] a, a < t ∧ t < gap a ∧ weight a - 1 / weight a < profile a t := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h.lt_gap),
      V.eventually (lt_mem_nhds E)] with t ht et v
    exact ⟨ht,et,v⟩
  exact S.exists

end OpenGap
end KiwiLean.R406
