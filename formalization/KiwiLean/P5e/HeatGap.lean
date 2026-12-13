import KiwiLean.P5e.HeatPrice

/-! The boundary price is logarithmic, but the drop between radii
ρ and 2ρ is bounded below by an absolute positive constant. The
function min(t,2a) avoids rounding any mesh cutoffs. -/
namespace KiwiLean.P5e
open Real Finset
noncomputable section

def budget (a : ℝ) := 1 + 2 * (log (a+1) - log a)
def drop : ℝ := exp (-1) * (exp (-(1:ℝ)/2) - exp (-1)) / 2

theorem drop_pos : 0 < drop := by
  have hh : exp (-1) < exp (-(1:ℝ)/2) := exp_lt_exp.mpr (by norm_num)
  exact div_pos (mul_pos (exp_pos _) (sub_pos.mpr hh)) (by norm_num)

variable {a h t : ℝ} {N : ℕ}

theorem log_cell (hh : 0 < h) (ht : h ≤ t) :
    h * (1/t) ≤ 2 * (log (t+h) - log t) := by
  have ht' := hh.trans_le ht
  have hu := log_le_sub_one_of_pos (show 0 < t/(t+h) by positivity)
  rw [log_div ht'.ne' (by positivity)] at hu
  have hc : h * (1/t) ≤ 2 * (1-t/(t+h)) := by
    field_simp
    nlinarith
  linarith

theorem price_cap (hh : 0 < h) (ha : h ≤ a) (hn : (N:ℝ)*h = 1) (s : ℝ) (hs : 0 ≤ s) :
    price N a h s ≤ budget a := by
  let f (i : ℕ) := log (timeAt a h i)
  have he (i : ℕ) :
      h*(decay h^i * heat (timeAt a h i) s) ≤ 2*(f (i+1)-f i) := by
    have hu := time_pos (hh.trans_le ha) hh i
    have hl : h ≤ timeAt a h i := ha.trans (le_add_of_nonneg_right (by positivity))
    have ht : timeAt a h (i+1) = timeAt a h i+h := by simp [timeAt]; ring
    unfold f
    rw [ht]
    exact (mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (heat_pos hu s).le
        (pow_le_one₀ (decay_pos hh).le (decay_le hh))).trans (heat_upper hu hs))
      hh.le).trans (log_cell hh hl)
  have hc := sum_le_sum (s := range N) fun i _ ↦ he i
  rw [← mul_sum,← mul_sum,sum_range_sub] at hc
  unfold f timeAt at hc
  rw [hn,Nat.cast_zero,zero_mul,add_zero] at hc
  exact add_le_add le_rfl hc

theorem heat_drop (ha : 0 < a) (ht : a ≤ t) (ht' : t ≤ 2*a) :
    exp (-(1:ℝ)/2)-exp (-1) ≤ 2*a*(heat t a - heat t (4*a)) := by
  have hp := ha.trans_le ht
  have h₁ : exp (-(1:ℝ)/2) ≤ exp (-a/(2*t)) := by
    rw [exp_le_exp,le_div_iff₀ (by positivity)]
    linarith
  have h₂ : exp (-(4*a)/(2*t)) ≤ exp (-1) := by
    rw [exp_le_exp,div_le_iff₀ (by positivity)]
    linarith
  have hm := heat_mono hp (show a ≤ 4*a by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht' (sub_nonneg.mpr hm))
  rw [heat,heat,← sub_div,mul_div_cancel₀ _ hp.ne']
  exact sub_le_sub h₁ h₂

theorem price_gap (ha : 0 < a) (ha' : a ≤ 1) (hh : 0 < h) (hn : (N:ℝ)*h = 1) :
    drop ≤ price N a h a - price N a h (4*a) := by
  let f (i : ℕ) := min (timeAt a h i) (2*a)
  have he (i : ℕ) (hi : i ∈ range N) :
      drop * (f (i+1)-f i) ≤ a * (h * (decay h ^ i *
        (heat (timeAt a h i) a - heat (timeAt a h i) (4*a)))) := by
    have hd := decay_min hh ((mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (mem_range.mp hi).le) hh.le).trans_eq hn)
    have ht : timeAt a h (i+1) = timeAt a h i+h := by simp [timeAt]; ring
    have hx : a ≤ timeAt a h i := le_add_of_nonneg_right (by positivity)
    have hm := sub_nonneg.mpr (heat_mono (time_pos ha hh i) (show a ≤ 4*a by linarith))
    unfold f
    rw [ht]
    rcases le_total (timeAt a h i) (2*a) with hu | hu
    · have h₁ := mul_le_mul_of_nonneg_left (heat_drop ha hx hu) (exp_pos (-1)).le
      have h₂ := mul_le_mul_of_nonneg_right hd (mul_nonneg ha.le hm)
      have hd' : drop ≤ a * (decay h ^ i *
          (heat (timeAt a h i) a - heat (timeAt a h i) (4*a))) := by
        unfold drop
        linarith only [h₁,h₂]
      rw [min_eq_left hu]
      refine (mul_le_mul_of_nonneg_left (show min (timeAt a h i+h) (2*a)-timeAt a h i ≤ h
        by linarith [min_le_left (timeAt a h i+h) (2*a)]) drop_pos.le).trans ?_
      exact (mul_le_mul_of_nonneg_right hd' hh.le).trans_eq (by ring)
    · rw [min_eq_right hu,min_eq_right (by linarith : 2*a ≤ timeAt a h i+h),
        sub_self,mul_zero]
      exact mul_nonneg ha.le (mul_nonneg hh.le (mul_nonneg
        (pow_nonneg (decay_pos hh).le _) hm))
  have hh' := sum_le_sum he
  rw [← mul_sum,sum_range_sub,← mul_sum,← mul_sum] at hh'
  have hf : f N - f 0 = a := by
    simp only [f,timeAt,hn,Nat.cast_zero,zero_mul,add_zero]
    rw [min_eq_right (by linarith : 2*a ≤ a+1),min_eq_left (by linarith : a ≤ 2*a)]
    ring
  rw [hf,mul_comm drop] at hh'
  refine (le_of_mul_le_mul_left hh' ha).trans_eq ?_
  simp only [price,mul_sub,sum_sub_distrib]
  ring

#print axioms price_cap
#print axioms price_gap
end
end KiwiLean.P5e