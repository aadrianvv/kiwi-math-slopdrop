import KiwiLean.R400.RadialStarTraceFourteen

/-! # The exact trimmed-box margin for R400 trace 14

The top strip has a closed radial safety collar of positive size inside the
true log radius. Every angular gap is trimmed by 1/200 of its own width
at each side, keeping the lower rectangle strictly away from the radial
slits. The unused angular margins have only the base linear trial. Even
after losing this energy saving in both margins, the strict flux separator
holds using rational arithmetic.
-/

set_option autoImplicit false

namespace KiwiLean.R400.RadialStarEnergy

noncomputable section

def effectiveWidth : ℝ := 183/50

def radialMargin : ℝ := (Real.log 39 - effectiveWidth)/2

def trimmedFraction : ℝ := 99/100

theorem radialMargin_pos : 0 < radialMargin := by
  unfold radialMargin effectiveWidth
  linarith [log_thirtyNine_lower]

theorem top_inside_star : radialMargin + effectiveWidth < Real.log 39 := by
  unfold radialMargin effectiveWidth
  linarith [log_thirtyNine_lower]

theorem upper_half_cell_fits {w : ℝ} (hw : w ≤ 2*Real.pi) :
    trimmedFraction*w/2 < effectiveWidth := by
  have piUpper := Real.pi_lt_d4
  unfold trimmedFraction effectiveWidth
  linarith

theorem mark_radius_literal : Real.exp (-Real.log 39) = (1/39:ℝ) := by
  rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]

/-- The local trimmed core plus the radial-only energy in its unused
left and right angular safety margins. -/
def trimmedEnergy (w : ℝ) : ℝ :=
  localEnergy effectiveWidth (trimmedFraction*w) +
    (w-trimmedFraction*w)/effectiveWidth

theorem trimmedEnergy_eq {w : ℝ} (hw : 0 < w) :
    trimmedEnergy w = w / effectiveWidth -
      (5/44 : ℝ) * trimmedFraction^2 * w^2 / effectiveWidth^2 := by
  unfold trimmedEnergy
  rw [localEnergy_eq]
  · ring
  · norm_num [effectiveWidth]
  · unfold trimmedFraction; positivity

theorem trimmed_energy_cap_lt_trace14_flux :
    (2*Real.pi)/effectiveWidth -
      (5/44 : ℝ) * trimmedFraction^2 * (2*Real.pi)^2 / (7*effectiveWidth^2) <
      2*Real.arcosh 7/Real.pi := by
  have plow : (31415/10000 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d4]
  have phigh : Real.pi ≤ (31416/10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have outer := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left phigh (by norm_num : (0:ℝ)≤2))
    (by norm_num [effectiveWidth] : 0 ≤ effectiveWidth)
  have sq : (2*(31415/10000 : ℝ))^2 ≤ (2*Real.pi)^2 :=
    pow_le_pow_left₀ (by norm_num) (mul_le_mul_of_nonneg_left plow (by norm_num)) _
  have saving := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left sq (by norm_num [trimmedFraction] :
      (0:ℝ) ≤ (5/44)*trimmedFraction^2)) (by positivity : 0 ≤ 7*effectiveWidth^2)
  have flux : 2*(21/8 : ℝ)/(31416/10000) ≤ 2*Real.arcosh 7/Real.pi :=
    (div_le_div_of_nonneg_left (by norm_num) Real.pi_pos phigh).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left arcosh_seven_lower.le (by norm_num)) Real.pi_pos.le)
  have numeric : 2*(31416/10000 : ℝ)/effectiveWidth -
      (5/44 : ℝ)*trimmedFraction^2*(2*(31415/10000 : ℝ))^2/(7*effectiveWidth^2) <
      2*(21/8 : ℝ)/(31416/10000) := by norm_num [effectiveWidth, trimmedFraction]
  exact (sub_le_sub outer saving).trans_lt (numeric.trans_le flux)

theorem total_trimmed_energy_lt_trace14_flux {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (positive : ∀ i ∈ s, 0 < w i) (ang : ∑ i ∈ s, w i = 2*Real.pi)
    (count : s.card ≤ 7) :
    (∑ i ∈ s, trimmedEnergy (w i)) < 2*Real.arcosh 7/Real.pi := by
  have ssum : 0 ≤ ∑ i ∈ s, w i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (w i))
  have nle : (s.card : ℝ) ≤ 7 := by exact_mod_cast count
  have cs := sq_sum_le_card_mul_sum_sq (s := s) (f := w)
  rw [ang] at cs
  have lower : (2*Real.pi)^2/7 ≤ ∑ i ∈ s, w i^2 :=
    (div_le_iff₀ (by norm_num : (0:ℝ)<7)).mpr
      (cs.trans ((mul_le_mul_of_nonneg_right nle ssum).trans_eq (mul_comm _ _)))
  let c : ℝ := (5/44)*trimmedFraction^2/effectiveWidth^2
  have id : (∑ i ∈ s, trimmedEnergy (w i)) =
      2*Real.pi/effectiveWidth - c * ∑ i ∈ s, w i^2 := by
    calc
      _ = ∑ i ∈ s, (w i/effectiveWidth - c * w i^2) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [trimmedEnergy_eq (positive i hi)]
        dsimp [c]
        ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, ang]
  rw [id]
  have bound := mul_le_mul_of_nonneg_left lower (by dsimp [c]; positivity : 0 ≤ c)
  have rewrite : c*((2*Real.pi)^2/7) =
      (5/44 : ℝ)*trimmedFraction^2*(2*Real.pi)^2/(7*effectiveWidth^2) := by
    dsimp [c]
    ring
  rw [rewrite] at bound
  exact (sub_le_sub_left bound _).trans_lt trimmed_energy_cap_lt_trace14_flux

end

end KiwiLean.R400.RadialStarEnergy
