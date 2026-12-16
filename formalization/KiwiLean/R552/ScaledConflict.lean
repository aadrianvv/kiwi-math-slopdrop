import KiwiLean.R552.ScaledLosses

/-!
# Contradiction from small high-activity discrepancy

The derivative pays for few imbalances while the optimal partition
forces many. These elementary bounds close the finite calculation.
-/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552.High.Scale

variable {d A P x K B I m F h ε p g r t : ℝ} (s : Scale d A P x K B I)
include s

lemma detection (hg₀ : 0 ≤ g) (hg : g*P^9 ≤ 1) (hf : F ≤ (2 * (A*d))/x + d*I)
    (hh : h ≤ 10*A) (hp : d*p ≤ x*g + (K+2) + 2*h + 4*F) : p * P^9 ≤ 36 := by
  have hd := s.degree
  have hp₀ := s.pos
  have ht : x*g * P^9 ≤ 2*d := by
    rw [mul_assoc]
    exact (mul_le_mul s.activity_hi hg (by positivity) (by positivity)).trans_eq (mul_one _)
  have hc : (K+2) * P^9 ≤ 2*d := by
    linarith only [mul_le_mul_of_nonneg_right s.cap (pow_nonneg hp₀.le 9),
      s.pow_le (show 12 ≤ 40 by decide)]
  have he : h * P^9 ≤ 10*d := by
    linarith only [mul_le_mul_of_nonneg_right hh (pow_nonneg hp₀.le 9),
      s.pow_edit (show 9 ≤ 40 by decide)]
  apply le_of_mul_le_mul_left _ hd
  linarith only [mul_le_mul_of_nonneg_right hp (pow_nonneg hp₀.le 9),
    ht,hc,he,s.free_degree_scaled hf]

lemma inverse_mass (hp₀ : 0 ≤ p) (hp : p*P^9 ≤ 36) :
    (x * ((2 * B + 2*(1000*A+1)) * (K+2)^2 * p)) * P ≤ 1440 * (A*d) := by
  have ha := s.edits
  have hd := s.degree
  have he := s.pos
  have hk := s.cap_pos
  have hb : 2 * B + 2*(1000*A+1) ≤ 5 * P^2 * A := by
    have hu := mul_le_mul_of_nonneg_right s.one (show 0 ≤ P*A by positivity)
    have hv := mul_le_mul_of_nonneg_right (show 2000 ≤ P by linarith only [s.base]) ha.le
    linarith only [s.bad_hi,s.lower,hu,hv]
  calc
    _ ≤ (2*d * ((5*P^2*A) * (2*P^3)^2 * p)) * P := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul s.activity_hi
        (mul_le_mul_of_nonneg_right
          (mul_le_mul hb (pow_le_pow_left₀ (by positivity) s.cap 2)
            (by positivity) (by positivity)) hp₀)
        (mul_nonneg (mul_nonneg
          (add_nonneg (mul_nonneg (by norm_num) s.bad) (by positivity)) (sq_nonneg _)) hp₀)
        (by positivity)) he.le
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hp (show 0 ≤ A*d by positivity)]

lemma skew_mass (hp₀ : 0 ≤ p) (hp : p*P^9 ≤ 36) : (A*d*p)*P ≤ 36*(A*d) := by
  have h₁ := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ s.one (show 1 ≤ 9 by decide)) hp₀
  rw [pow_one] at h₁
  linarith only [mul_le_mul_of_nonneg_left (h₁.trans hp)
    (mul_nonneg s.edits.le s.degree.le)]

theorem conflict (hm₀ : 0 ≤ m) (hm : m ≤ B/x + I)
    (hf : F ≤ (2 * (A*d))/x + d*I) (hh : h ≤ 10*A)
    (he : 0 ≤ ε) (he' : 1000000*ε ≤ 1) (hb : 10000*ε*B ≤ A)
    (hg₀ : 0 ≤ g) (hg : g*P^9 ≤ 1)
    (hp₀ : 0 ≤ p) (hp : d*p ≤ x*g + (K+2) + 2*h + 4*F)
    (hr : r ≤ F + B*(3*P) +
      ((x * ((B * (K+2)) * m) + B * (1 + 3*P + d * (3*P) / K)) +
        (B + 2*h) * (ε*d+B)))
    (ht : t ≤ (2 * (A*d) + 2 * B * d) * (3*P + (3*P+2)) / K)
    (hs : A*d ≤ A*d*p + (d/1000)*h +
      3 * (x * ((2 * B + 2*(1000*A+1)) * (K+2)^2 * p)) + 6*(r+t)) :
    False := by
  have hdet := s.detection hg₀ hg hf hh hp
  have hrow := s.row_loss hm₀ hm hf hh he he' hb hr
  have hcap := (mul_le_mul_of_nonneg_right ht s.pos.le).trans s.cap_loss
  have ha := mul_pos s.edits s.degree
  linarith only [mul_le_mul_of_nonneg_right hs s.pos.le,s.skew_mass hp₀ hdet,
    mul_le_mul_of_nonneg_right hh (mul_nonneg s.degree.le s.pos.le),
    s.inverse_mass hp₀ hdet,mul_le_mul_of_nonneg_right hrow s.pos.le,hcap,
    mul_le_mul_of_nonneg_right s.base ha.le,ha]

#print axioms conflict
end KiwiLean.R552.High.Scale
