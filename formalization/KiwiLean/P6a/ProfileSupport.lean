module

public import KiwiLean.P6a.Scalar

/-! A one-sided supporting estimate at each positive collision probability. -/
@[expose] public section
namespace KiwiLean.P6a.Scalar
open Set Real

variable {h : ℝ → ℝ} {p : ℝ}

/-- Uniform bound on the downward secants to the right of p. At a
reciprocal integer the tangent bound for log suffices, since the
profile agrees with the negative logarithm there. -/
theorem Profile.support (P : Profile h) (hp : p ∈ Ioc (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ Ioc (0:ℝ) 1, h p ≤ h q + C * max (q-p) 0 := by
  suffices right : ∃ C : ℝ, 0 < C ∧ ∀ q ∈ Ioc (0:ℝ) 1, p ≤ q → h p ≤ h q + C * (q-p) by
    obtain ⟨C,hC,h⟩ := right
    refine ⟨C,hC,fun q hq => ?_⟩
    rcases le_total p q with hl | hl
    · rw [max_eq_left (sub_nonneg.mpr hl)]
      exact h q hq hl
    · rw [max_eq_right (sub_nonpos.mpr hl), mul_zero, add_zero]
      exact P.anti hq hp hl
  obtain ⟨k,hk,hbranch⟩ := branch hp
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  obtain ⟨t,ht,he⟩ := param hk' hbranch
  have hh : h p = H k t := by rw [← he, P k hk t ht]
  by_cases hsing : h p = -log p
  · refine ⟨1/p,one_div_pos.mpr hp.1,fun q hq _ => ?_⟩
    have hl := log_le_sub_one_of_pos (div_pos hq.1 hp.1)
    rw [log_div hq.1.ne' hp.1.ne'] at hl
    rw [hsing, show 1/p * (q-p) = q/p - 1 by field_simp [hp.1.ne']]
    linarith only [P.log_lower hq, hl]
  have ht' : t ∈ Ioo (0:ℝ) 1 := by
    refine ⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩
    · rintro rfl
      exact hsing (by rw [hh, ← he, H_zero, X_zero, one_div, log_inv, neg_neg])
    · rintro rfl
      exact hsing (by rw [hh, ← he, H_one, X_one, one_div, log_inv, neg_neg])
  have hd := sub_pos.mpr ht'.2
  have hn := neg_pos.mpr (log_neg ht'.1 ht'.2)
  refine ⟨(k+t)*(-log t)/(1-t), div_pos (mul_pos (add_pos hk' ht'.1) hn) hd, ?_⟩
  intro q hq hl
  have hs := P.slope hk ht' hq (he.trans_le hl)
  rw [he, ← hh] at hs
  rw [← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ hd]
  linarith only [hs]

end KiwiLean.P6a.Scalar
