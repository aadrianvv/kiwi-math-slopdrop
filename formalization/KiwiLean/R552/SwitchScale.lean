import KiwiLean.R552.DetectSkew

/-!
# Scales for the finite high-activity argument

P dominates the absolute threshold constant as well as U. The
large spare powers let the same estimates apply to bounded and to
unbounded end windows. A is the edit count divided by d, B the size
of the exceptional set, and I the isolated vacancy budget.
-/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552.High

structure Scale (d A P x K B I : ℝ) : Prop where
  degree : 0 < d
  edits : 0 < A
  base : 100000000 ≤ P
  big : P^40 ≤ d
  small : P^40 * A ≤ d
  lower : 1 ≤ P^2 * A
  activity : 0 < x
  activity_lo : d ≤ x * P
  activity_hi : x ≤ 2*d
  cap_lo : P^3 ≤ K
  cap_hi : K+5 ≤ 2*P^3
  bad : 0 ≤ B
  bad_hi : B ≤ P * A
  isolated : 0 ≤ I
  isolated_hi : I * P^20 ≤ 1

namespace Scale

variable {d A P x K B I : ℝ} (s : Scale d A P x K B I)
include s

lemma one : 1 ≤ P := by linarith only [s.base]
lemma pos : 0 < P := by linarith only [s.base]
lemma cap_pos : 0 < K := lt_of_lt_of_le (pow_pos s.pos 3) s.cap_lo
lemma cap : K+2 ≤ 2*P^3 := by linarith only [s.cap_hi]

lemma pow_le {i : ℕ} (hi : i ≤ 40) : P^i ≤ d :=
  (pow_le_pow_right₀ s.one hi).trans s.big

lemma pow_edit {i : ℕ} (hi : i ≤ 40) : P^i * A ≤ d :=
  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ s.one hi) s.edits.le).trans s.small

lemma pow_iso {i : ℕ} (hi : i ≤ 20) : I * P^i ≤ 1 :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s.one hi) s.isolated).trans s.isolated_hi

lemma inv_activity : d/x ≤ P := by
  rw [div_le_iff₀ s.activity,mul_comm]
  exact s.activity_lo

lemma bad_size : 2*B ≤ d := by
  have hh := mul_le_mul_of_nonneg_right s.bad_hi (show (0:ℝ) ≤ 2 by norm_num)
  have he := mul_le_mul_of_nonneg_right (show 2 ≤ P by linarith only [s.base])
    (mul_nonneg s.pos.le s.edits.le)
  linarith only [hh,he,s.pow_edit (show 2 ≤ 40 by decide)]

lemma free_bad {m : ℝ} (hm : m ≤ B/x + I) : m * P^5 ≤ 2 := by
  have hp := s.pos
  have hd := s.degree
  have hh : B / x ≤ P^2 * A / d := by
    rw [le_div_iff₀ hd]
    calc
      _ = B * (d/x) := by ring
      _ ≤ (P*A) * P := mul_le_mul s.bad_hi s.inv_activity
        (div_nonneg hd.le s.activity.le) (mul_nonneg hp.le s.edits.le)
      _ = _ := by ring
  have hv : (B / x) * P^5 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right hh (pow_nonneg hp.le 5)).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ hd,one_mul]
    linarith only [s.pow_edit (show 7 ≤ 40 by decide)]
  linarith only [hv,s.pow_iso (show 5 ≤ 20 by decide),
    mul_le_mul_of_nonneg_right hm (pow_nonneg hp.le 5)]

lemma free_degree {F : ℝ} (hf : F ≤ (2 * (A*d))/x + d*I) :
    F ≤ 2*A*P + d*I := by
  refine hf.trans (add_le_add_left ?_ _)
  rw [← mul_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left s.inv_activity (mul_nonneg (by norm_num) s.edits.le)

lemma free_degree_scaled {F : ℝ} (hf : F ≤ (2 * (A*d))/x + d*I) :
    F * P^9 ≤ 3*d := by
  have hu := mul_le_mul_of_nonneg_right (s.free_degree hf) (pow_nonneg s.pos.le 9)
  linarith only [hu,s.pow_edit (show 10 ≤ 40 by decide),
    mul_le_mul_of_nonneg_left (s.pow_iso (show 9 ≤ 20 by decide)) s.degree.le]

lemma free_edit_scaled {F : ℝ} (hf : F ≤ (2 * (A*d))/x + d*I) :
    F * P ≤ 3*(A*d) := by
  have hu := mul_le_mul_of_nonneg_right (s.free_degree hf) s.pos.le
  have hi : I*P ≤ A := by
    apply le_of_mul_le_mul_left _ (pow_pos s.pos 2)
    linarith only [s.lower,s.pow_iso (show 3 ≤ 20 by decide)]
  linarith only [hu,mul_le_mul_of_nonneg_left (s.pow_le (show 2 ≤ 40 by decide)) s.edits.le,
    mul_le_mul_of_nonneg_left hi s.degree.le]

end Scale
#print axioms Scale.free_edit_scaled
end KiwiLean.R552.High
