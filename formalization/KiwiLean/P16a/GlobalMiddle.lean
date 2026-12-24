module

public import KiwiLean.P16a.Moderate
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Uniform comparison of the exponential and logarithmic terms of the
global scale on either side of the critical window. -/
@[expose] public section
namespace KiwiLean.P16a
open Filter Real

private lemma middle_ratio {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    exp x / (1+x) ≤ exp y / (1+y) := by
  have hp := hx.trans h
  rw [div_le_div_iff₀ (by positivity) (by positivity),
    show exp y = exp x * exp (y-x) by rw [← exp_add]; ring_nf, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos x).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp (y-x)) (by positivity))
  linarith only [mul_nonneg (sub_nonneg.mpr h) hx]

private lemma middle_comparison {L U d : ℝ} (hL : 0 < L)
    (hu : 1 < U) (hu' : U ≤ L) (hd : 0 ≤ d)
    (hs : U^2 ≤ L → d ≤ 1) (hb : d ≤ log L / 2) :
    exp d/(1+d) ≤ 100 * U/log U := by
  have hu₀ := zero_lt_one.trans hu
  have hlog := log_pos hu
  rcases le_total (U^2) L with h | h
  · have hh : exp d ≤ 3 := (exp_le_exp.mpr (hs h)).trans exp_one_lt_three.le
    refine le_trans ((div_le_iff₀ (by positivity : 0 < 1+d)).mpr
      (show exp d ≤ 3*(1+d) by linarith)) ?_
    exact (le_div_iff₀ hlog).mpr (by linarith [log_le_sub_one_of_pos hu₀])
  · refine (middle_ratio hd hb).trans ?_
    rw [exp_half,exp_log hL,div_le_div_iff₀ (by linarith) hlog]
    have h₁ := sqrt_le_iff.mpr ⟨hu₀.le,h⟩
    have h₂ := mul_le_mul_of_nonneg_left (log_le_log hu₀ hu') hu₀.le
    have h₃ := mul_le_mul_of_nonneg_right h₁ hlog.le
    linarith only [h₂,h₃,hu₀,mul_pos hu₀ hlog]

/-- At the two-thirds threshold it suffices to test the profile at distance
one half of the threshold divided by L. This avoids restrictions on how
small the actual exponent v may be. -/
private lemma middle_large {L X v : ℝ} (hL : 2 ≤ L) (hJ : 2 ≤ log L)
    (hX : 64 * log L ≤ X) (hpow : X^3 = L)
    (hv : v ≤ 1-X^2/(2*L)) :
    log L/2 ≤ L*B v ∧ L ≤ exp (L*B v)/(1+L*B v) := by
  have hX' : 1 < X := by linarith
  have hl : 0 < L := by linarith
  have xp : 0 < X := by linarith
  have ht : X^2/(2*L) < 1/2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [hpow,mul_lt_mul_of_pos_left hX' (sq_pos_of_pos xp)]
  have he : X/16 = L * ((X^2/(2*L))^2/4) := by
    rw [← hpow]
    field_simp
    norm_num
  have hd : 2 * log L ≤ L * B v := calc
    _ ≤ X/16 := by linarith
    _ = _ := he
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((B_near_one (by positivity) ht).1.trans (antitone_B hv)) hl.le
  have hd' := mul_le_mul_of_nonneg_left (B_le_half v) hl.le
  refine ⟨by linarith,(le_div_iff₀ (by linarith)).mpr ?_⟩
  refine le_trans ?_ (exp_le_exp.mpr hd)
  rw [two_mul,exp_add,exp_log hl]
  exact mul_le_mul_of_nonneg_left (by linarith) hl.le


private lemma middle_small {L U v : ℝ} (hL : 16 ≤ L) (hu : 0 ≤ U) (hu' : U^2 ≤ L)
    (hv : 1-U/L ≤ v) : L * B v ≤ 1 := by
  have hl : 0 < L := by linarith
  rcases hu.eq_or_lt with h | h
  · rw [← h,zero_div,sub_zero] at hv
    have := antitone_B hv
    rw [B_one] at this
    exact (mul_nonpos_of_nonneg_of_nonpos hl.le this).trans zero_le_one
  have ht : U/L ≤ 1/4 := by
    rw [div_le_iff₀ hl]
    nlinarith only [hu',sq_nonneg (U-2),hL]
  have h₁ := (antitone_B hv).trans (B_near_one (div_pos h hl) (by linarith)).2
  have h₂ : (U/L)^2/(4*(1-2*(U/L))) ≤ (U/L)^2 :=
    div_le_self (by positivity) (by linarith)
  refine (mul_le_mul_of_nonneg_left (h₁.trans h₂) hl.le).trans ?_
  field_simp
  exact hu'

/-- The three comparisons needed for the global scale, uniformly in t. -/
theorem global_middle :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → t ≤ n →
      let L := log n
      let J := log L
      let U := log ((n:ℝ)/t)
      let v := min 1 ((log t+J)/L)
      let d := L*B v
      (U ≤ L^(1/3:ℝ) → d ≤ 1) ∧
      (L^(1/3:ℝ) ≤ U → U ≤ L^(2/3:ℝ) →
        J/2 ≤ d ∨ exp d/(1+d) ≤ 100 * U/log U) ∧
      (L^(2/3:ℝ) ≤ U → J/2 ≤ d ∧ L ≤ exp d/(1+d)) := by
  have hL := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).bound
    (by norm_num : (0:ℝ) < 1/64)
  filter_upwards [hL.eventually_ge_atTop 16,(tendsto_log_atTop.comp hL).eventually_ge_atTop 2,
    hL.eventually hs] with n hl hj hx t ht htn
  intro L J U v d
  let X := L^(1/3:ℝ)
  change 16 ≤ L at hl
  change 2 ≤ log L at hj
  change ‖log L‖ ≤ (1/64:ℝ)*‖X‖ at hx
  have hp : 0 < L := by linarith
  have xp : 0 < X := rpow_pos_of_pos hp _
  rw [norm_of_nonneg (by linarith : 0 ≤ log L),norm_of_nonneg xp.le] at hx
  have hx' : 64 * log L ≤ X := by linarith
  have hx₀ : 1 < X := by linarith
  have hpow : X^3 = L := by
    unfold X
    rw [← rpow_mul_natCast hp.le]
    norm_num
  have hpow' : L^(2/3:ℝ) = X^2 := by
    unfold X
    rw [← rpow_mul_natCast hp.le]
    norm_num
  have hp' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hn := hp'.trans_le (Nat.cast_le.mpr htn)
  have he : U = L-log t := log_div hn.ne' hp'.ne'
  have hu : 0 ≤ U := by rw [he]; exact sub_nonneg.mpr (log_le_log hp' (Nat.cast_le.mpr htn))
  have hu' : U ≤ L := by rw [he]; exact sub_le_self _ (log_nonneg (Nat.one_le_cast.mpr ht))
  have hv : 1-U/L ≤ v := by
    refine le_min (sub_le_self _ (by positivity)) ?_
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hp]
    unfold J
    linarith
  have hs' : U^2 ≤ L → d ≤ 1 := fun h => middle_small hl hu h hv
  refine ⟨fun h => hs' ?_,fun h _ => ?_,fun h => ?_⟩
  · refine (pow_le_pow_left₀ hu h 2).trans ?_
    linarith only [hpow,mul_lt_mul_of_pos_left hx₀ (sq_pos_of_pos xp)]
  · rcases le_total (J/2) d with hd | hd
    · exact Or.inl hd
    · exact Or.inr (middle_comparison hp (hx₀.trans_le h) hu'
        (mul_nonneg hp.le (B_nonneg v)) hs' hd)
  · rw [hpow'] at h
    refine middle_large (by linarith) hj hx' hpow ((min_le_right _ _).trans ?_)
    unfold J
    field_simp
    linarith only [h,he,hx',hj,mul_lt_mul_of_pos_left hx₀ xp]

end KiwiLean.P16a
