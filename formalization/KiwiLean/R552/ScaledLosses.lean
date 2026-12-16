import KiwiLean.R552.SwitchScale

/-!
# Uniform losses in the directed-switch budget
-/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552.High.Scale

variable {d A P x K B I m F h ε : ℝ} (s : Scale d A P x K B I)
include s

lemma bad_inverse (hm₀ : 0 ≤ m) (hm : m ≤ B/x + I) :
    (x * (B * (K+2) * m)) * P ≤ 8*(A*d) := by
  have hp := s.pos
  have hk := s.cap_pos
  have hd := s.degree
  have ha := s.edits
  have hb := s.bad
  calc
    _ ≤ (2*d * (P*A * (2*P^3) * m)) * P := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul s.activity_hi (mul_le_mul_of_nonneg_right
          (mul_le_mul s.bad_hi s.cap (by positivity) (by positivity)) hm₀)
          (by positivity) (by positivity)) hp.le
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left (s.free_bad hm) (mul_nonneg ha.le hd.le)]

lemma bad_filter :
    (B * (1 + 3*P + d*(3*P)/K)) * P ≤ 7*(A*d) := by
  have hp := s.pos
  have hk := s.cap_pos
  have hd := s.degree
  have ha := s.edits
  have hh : B * (1 + 3*P) * P ≤ 4*(A*d) := by
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul s.bad_hi
      (show 1+3*P ≤ 4*P by linarith only [s.one]) (by positivity) (by positivity)) hp.le) ?_
    linarith only [mul_le_mul_of_nonneg_right (s.pow_le (show 3 ≤ 40 by decide)) ha.le]
  have hv : B * (d*(3*P)/K) * P ≤ 3*(A*d) := by
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hk]
    linarith only [mul_le_mul_of_nonneg_right s.bad_hi (show 0 ≤ d*P^2 by positivity),
      mul_le_mul_of_nonneg_right s.cap_lo (show 0 ≤ A*d by positivity)]
  linarith only [hh,hv]

lemma bad_neighbors : B * (3*P) * P ≤ 3*(A*d) := by
  linarith only [mul_le_mul_of_nonneg_right s.bad_hi (sq_nonneg P),
    mul_le_mul_of_nonneg_right (s.pow_le (show 3 ≤ 40 by decide)) s.edits.le]

lemma low_load (he : 0 ≤ ε) (he' : 1000000*ε ≤ 1) (hb : 10000*ε*B ≤ A)
    (hh : h ≤ 10*A) :
    10000 * ((B + 2*h) * (ε*d+B)) ≤ 3*(A*d) := by
  have hd := s.degree
  have ha := s.edits
  have hp := s.pos
  have hb₀ := s.bad
  have h₁ : 10000 * (B * (ε*d)) ≤ A*d := by
    linarith only [mul_le_mul_of_nonneg_right hb hd.le]
  have h₂ : 10000 * (2*h * (ε*d)) ≤ A*d := by
    linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ ε*d by positivity),
      mul_le_mul_of_nonneg_right he' (show 0 ≤ A*d by positivity),
      mul_pos ha hd]
  have h₃ : 10000 * ((B + 2*h) * B) ≤ A*d := by
    have hu : B + 2*h ≤ 2*P*A := by
      linarith only [s.bad_hi,hh,
        mul_le_mul_of_nonneg_right (show 20 ≤ P by linarith only [s.base]) ha.le]
    have hz := mul_le_mul hu s.bad_hi hb₀ (by positivity)
    have ht := mul_le_mul_of_nonneg_right (show 20000 ≤ P by linarith only [s.base])
      (show 0 ≤ P^2*A^2 by positivity)
    linarith only [hz,ht,mul_le_mul_of_nonneg_right
      (s.pow_edit (show 3 ≤ 40 by decide)) ha.le]
  linarith only [h₁,h₂,h₃]

lemma cap_loss :
    ((2 * (A*d) + 2 * B * d) * (3*P + (3*P+2)) / K) * P ≤ 32*(A*d) := by
  have hd := s.degree
  have ha := s.edits
  have hp := s.pos
  have h₁ : 2 * (A*d) + 2 * B * d ≤ 4 * P * (A*d) := by
    linarith only [mul_le_mul_of_nonneg_right s.bad_hi hd.le,
      mul_le_mul_of_nonneg_right s.one (show 0 ≤ A*d by positivity)]
  have h₂ : 3*P + (3*P+2) ≤ 8*P := by linarith only [s.one]
  rw [div_mul_eq_mul_div,div_le_iff₀ s.cap_pos]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity) (by positivity)) hp.le,
    mul_le_mul_of_nonneg_right s.cap_lo (show 0 ≤ A*d by positivity)]

lemma row_loss {r : ℝ} (hm₀ : 0 ≤ m) (hm : m ≤ B/x + I)
    (hf : F ≤ (2 * (A*d))/x + d*I) (hh : h ≤ 10*A)
    (he : 0 ≤ ε) (he' : 1000000*ε ≤ 1) (hb : 10000*ε*B ≤ A)
    (hr : r ≤ F + B*(3*P) +
      ((x * ((B * (K+2)) * m) + B * (1 + 3*P + d * (3*P) / K)) +
        (B + 2*h) * (ε*d+B))) :
    10000*r ≤ 4*(A*d) := by
  have hv := s.low_load he he' hb hh
  apply le_of_mul_le_mul_right _ s.pos
  have hd := s.degree
  have ha := s.edits
  linarith only [mul_le_mul_of_nonneg_right hr s.pos.le,s.bad_inverse hm₀ hm,
    s.bad_filter,s.bad_neighbors,s.free_edit_scaled hf,mul_le_mul_of_nonneg_right hv s.pos.le,
    mul_le_mul_of_nonneg_right s.base (show 0 ≤ A*d by positivity),mul_pos ha hd]

#print axioms row_loss
#print axioms cap_loss
end KiwiLean.R552.High.Scale
