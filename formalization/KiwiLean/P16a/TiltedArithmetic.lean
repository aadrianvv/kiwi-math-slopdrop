module

public import KiwiLean.P16a.GlobalLower

/-! Estimates for the common exponent used in tilted thinning. -/

@[expose] public section
namespace KiwiLean.P16a
open Filter Real

private theorem tilted_root_bound {L d u : ℝ} (hd : 0 < d) (hd' : d ≤ L/6)
    (h : ∀ p : ℕ, 3 ≤ p → u ≤ L/p+((p:ℝ)-2)*d) :
    u ≤ 3*√(L*d) := by
  have hL : 0 < L := by linarith
  let w := √(L*d)
  have hw : 0 < w := by unfold w; positivity
  have he : w^2 = L*d := sq_sqrt (by positivity)
  have hw' : 2*d < w := by
    nlinarith only [he,mul_le_mul_of_nonneg_right hd' hd.le,sq_pos_of_pos hd,hw]
  let p := ⌈w/d⌉₊
  have hp : w/d ≤ p := Nat.le_ceil _
  have hp' : (p:ℝ) < w/d+1 := Nat.ceil_lt_add_one (by positivity)
  have hp₂ : (2:ℝ) < p := ((lt_div_iff₀ hd).mpr hw').trans_le hp
  have hp₃ : 3 ≤ p := Nat.succ_le_of_lt (by exact_mod_cast hp₂)
  have hp₀ : 0 < (p:ℝ) := by linarith
  have hi : L/p ≤ w := by
    apply (div_le_iff₀ hp₀).mpr
    apply (mul_le_mul_iff_left₀ hd).mp
    linarith only [he,mul_le_mul_of_nonneg_left ((div_le_iff₀ hd).mp hp) hw.le]
  have hi' : ((p:ℝ)-2)*d ≤ w := by
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ hd] at hp'
    linarith
  change u ≤ 3*w
  linarith only [h p hp₃, hi, hi', hw]

private theorem tilted_arity {L T J d : ℝ} (hl : 0 < L)
    (hθ : 1/2 ≤ min 1 ((T+J)/L)) (hd : L * B (min 1 ((T+J)/L)) ≤ d)
    (p : ℕ) (hp : 3 ≤ p) : L-T-J ≤ L/p+((p:ℝ)-2)*d := by
  let θ := min 1 ((T+J)/L)
  have hp' : 3 ≤ (p:ℝ) := by exact_mod_cast hp
  have h₁ := (D_le_iff_budget.mp (D_le_B (θ := θ) (by change 1/2 ≤ θ at hθ; linarith))
    p hp).trans (min_le_right _ _)
  have h₂ := (le_div_iff₀ hl).mp h₁
  rw [← mul_one_div L]
  linarith only [h₂,mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ (p:ℝ)-2)]

private theorem tilted_large :
    ∀ᶠ n : ℕ in atTop, 1 < n ∧ 100 ≤ log (log n) := by
  have hj : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  exact (eventually_gt_atTop 1).and (hj.eventually_ge_atTop _)

/-- The shifted envelope satisfies every integral arity constraint.
The constraint at an arity close to √(L/d) also controls the overall gap. -/
theorem tilted_parameters :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → t ≤ n →
      let L := log n
      let J := log L
      let U := log ((n:ℝ)/t)
      let d := max (shiftedExponent n t) ((J+log J)/2)
      0.505*L ≤ log t → d ≤ L/6 ∧ U-J ≤ 3*√(L*d) ∧
        ∀ p : ℕ, 3 ≤ p → U-J ≤ L/p+((p:ℝ)-2)*d := by
  filter_upwards [tilted_large] with n hn t ht _ L J U d hT
  have hl : 0 < L := log_pos (by exact_mod_cast hn.1)
  have hj : 100 ≤ J := hn.2
  have hj' : 0 < J := by linarith
  have hθ : 1/2 ≤ min 1 ((log t+J)/L) :=
    le_min (by norm_num) ((le_div_iff₀ hl).mpr (by linarith))
  have hd : 0 < d := lt_of_lt_of_le
    (by linarith [log_nonneg (by linarith : 1 ≤ J)] : 0 < (J+log J)/2) (le_max_right _ _)
  have hd' : d ≤ L/6 := by
    apply max_le
    · have h := mul_le_mul_of_nonneg_left ((antitone_B hθ).trans_eq B_half) hl.le
      exact h.trans_eq (by ring)
    have h := log_le_sub_one_of_pos (show 0 < L/12 by positivity)
    rw [log_div hl.ne' (by norm_num)] at h
    rw [show log L = J from rfl] at h
    linarith only [log_le_sub_one_of_pos hj',log_le_sub_one_of_pos (by norm_num : (0:ℝ)<12),h,hj]
  have ha : ∀ p : ℕ, 3 ≤ p → U-J ≤ L/p+((p:ℝ)-2)*d := by
    unfold U
    rw [log_div (by exact_mod_cast (show n ≠ 0 by omega)) (by exact_mod_cast (show t ≠ 0 by omega))]
    exact tilted_arity hl hθ (le_max_left _ _)
  exact ⟨hd',tilted_root_bound hd hd' ha,ha⟩

private theorem tilted_log_compare {d G : ℝ} (hd : 50 ≤ d) (hg : 0 < G)
    (h : exp d ≤ 4*d*G) : exp d ≤ 100*G*log G := by
  have hd' : 0 < d := by linarith
  have hl := log_le_log (exp_pos _) h
  rw [log_exp, log_mul (by positivity) hg.ne', log_mul (by norm_num) hd'.ne'] at hl
  have hl' := log_le_sub_one_of_pos (show 0 < d/4 by positivity)
  rw [log_div hd'.ne' (by norm_num)] at hl'
  have hg' : d/2 ≤ log G := by
    linarith only [hl,hl',hd,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  refine h.trans ?_
  linarith only [mul_le_mul_of_nonneg_left hg' hg.le,mul_pos hd' hg]

private theorem tilted_cutoff {L J U G : ℝ} (hl : 0 < L) (hj : J = log L)
    (hJ : 100 ≤ J) (hu : √(L*J) ≤ U) (hu' : U ≤ L)
    (hg : 0 < G) (hg' : U/log (2+U/J) ≤ G) :
    exp ((J+log J)/2) ≤ 4*((J+log J)/2)*G := by
  have hj' : 0 < J := by linarith
  have hu₀ : 0 ≤ U := (sqrt_nonneg _).trans hu
  have he : exp ((J+log J)/2) = √(L*J) := by
    rw [show J+log J = log (L*J) by rw [log_mul hl.ne' hj'.ne', ← hj],
      sqrt_eq_rpow, rpow_def_of_pos (by positivity), mul_one_div]
  have hh : 0 < log (2+U/J) :=
    log_pos (by linarith [div_nonneg hu₀ hj'.le])
  have hl' : 2 ≤ L := by linarith [log_le_sub_one_of_pos hl]
  have hw : log (2+U/J) ≤ 2*J := by
    have hc : 2+U/J ≤ 2*L := by
      linarith [(div_le_self hu₀ (by linarith : 1 ≤ J)).trans hu']
    have hh' := log_le_log (by positivity) hc
    rw [log_mul (by norm_num) hl.ne'] at hh'
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [he,mul_comm _ G]
  exact (hu.trans ((div_le_iff₀ hh).mp hg')).trans (mul_le_mul_of_nonneg_left
    (by linarith [log_nonneg (by linarith : 1 ≤ J)]) hg.le)

/-- Above the transition, the logarithmic cutoff and shifted exponent
both fit within a single logarithmic factor of the global scale. -/
theorem tilted_compare :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → t ≤ n →
      let L := log n
      let J := log L
      let U := log ((n:ℝ)/t)
      let d := max (shiftedExponent n t) ((J+log J)/2)
      0.505*L ≤ log t → √(L*J) ≤ U →
      exp d ≤ 100 * globalScale n t * log (globalScale n t) := by
  filter_upwards [tilted_large] with n hn t ht htn L J U d _ hw
  have hl : 0 < L := log_pos (by exact_mod_cast hn.1)
  have hj : 100 ≤ J := hn.2
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hu : U ≤ L := log_le_log
    (div_pos (zero_lt_one.trans_le (ht'.trans (by exact_mod_cast htn))) (zero_lt_one.trans_le ht'))
    (div_le_self (by positivity) ht')
  have hg : 0 < globalScale n t :=
    lt_of_lt_of_le (by linarith : 0 < J) ((le_max_left _ _).trans (le_max_left _ _))
  have hd : 50 ≤ d := le_trans
    (by linarith [log_nonneg (by linarith : 1 ≤ J)] : 50 ≤ (J+log J)/2) (le_max_right _ _)
  apply tilted_log_compare hd hg
  rcases max_choice (shiftedExponent n t) ((J+log J)/2) with h|h
  · have h' : exp d/(1+d) ≤ globalScale n t := by
      rw [show d = shiftedExponent n t from h]
      exact le_max_right _ _
    rw [mul_comm _ (globalScale n t)]
    exact ((div_le_iff₀ (by linarith : 0 < 1+d)).mp h').trans
      (mul_le_mul_of_nonneg_left (by linarith) hg.le)
  · rw [show d = (J+log J)/2 from h]
    exact tilted_cutoff hl rfl hj hw hu hg ((le_max_right _ _).trans (le_max_left _ _))

end KiwiLean.P16a
