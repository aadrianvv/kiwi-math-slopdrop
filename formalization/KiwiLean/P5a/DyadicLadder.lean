module

public import KiwiLean.P5a.UpperDyadic
public import KiwiLean.P5a.DensityCode
public import KiwiLean.P5a.ScanBudget

/-! # Clipped precision ladder and absorption of all additive terms

At dyadic density ρ = 2^i, exactly i steps suffice, padding a completed
ladder with repetitions of precision one. The additive hypothesis of
refinement_sum is uniform over all trees with the given mean bound. -/

@[expose] public section
namespace KiwiLean.P5a.SparseReplay
open Real Finset Filter
open scoped BigOperators

set_option maxHeartbeats 1000000

variable {i j m : ℕ} {ρ R A : ℝ} {D : ClockTree}

noncomputable def precision (R : ℝ) (j : ℕ) := max 1 (R / (2:ℝ)^j)

theorem precision_first (hR : 1 ≤ R) : precision R 0 = R := by
  simp [precision,max_eq_right hR]

theorem precision_last (hR : R ≤ (2:ℝ)^i) : precision R i = 1 :=
  max_eq_left ((div_le_one (by positivity)).mpr hR)

theorem precision_ge_one (R : ℝ) (j : ℕ) : 1 ≤ precision R j := le_max_left _ _

theorem precision_antitone (hR : 0 ≤ R) : Antitone (precision R) := by
  intro i j hij
  exact max_le_max le_rfl (div_le_div_of_nonneg_left hR (by positivity)
    (pow_le_pow_right₀ (by norm_num) hij))

theorem precision_upper (hR : 1 ≤ R) (j : ℕ) : precision R j ≤ R :=
  ((precision_antitone (zero_le_one.trans hR)) (Nat.zero_le j)).trans_eq (precision_first hR)

theorem precision_step (hR : 0 ≤ R) (j : ℕ) : precision R j ≤ 1 + R * (1/2:ℝ)^j := by
  rw [precision,one_div,inv_pow,← div_eq_mul_inv]
  apply max_le
  · exact le_add_of_nonneg_right (by positivity)
  · exact le_add_of_nonneg_left zero_le_one

theorem precision_log (hR : 1 ≤ R) (j : ℕ) :
    log (R / precision R (j+1)) ≤ (j:ℝ)+1 := by
  have hp := zero_lt_one.trans_le (precision_ge_one R (j+1))
  have hb : R / precision R (j+1) ≤ (2:ℝ)^(j+1) := by
    rw [div_le_iff₀ hp,mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (le_max_right 1 _)
  have he := log_le_log (div_pos (zero_lt_one.trans_le hR) hp) hb
  rw [log_pow,Nat.cast_succ] at he
  exact he.trans (mul_le_of_le_one_right (by positivity)
    (by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]))

theorem factor_log_bound (hρ : 1 ≤ ρ) (hD : ∀ l p, 0 ≤ D l p)
    (hmean : ∀ l, (𝔼 p, D l p) ≤ ρ) (m : ℕ) :
    log (codingFactor (ρ^(1/3:ℝ)) (levelLoss ρ D) m) ≤ 5 * log (2*ρ) := by
  let A := codingFactor (ρ^(1/3:ℝ)) (levelLoss ρ D) m
  have hr := zero_lt_one.trans_le hρ
  have hA : 1 ≤ A := DensityCode.factor_ge_one hr hD hmean m
  have hk := one_le_rpow hρ (by norm_num : (0:ℝ) ≤ 1/3)
  have he := levelLoss_bounds hr hD hmean
  have hb : A ≤ 1 + 16*ρ :=
    add_le_add_right ((div_le_self (lossHistory_nonneg (m := m+1) (fun l _ => (he l).1)) hk).trans
      (lossHistory_le hr.le (fun l _ => by linarith only [(he l).2,hr]))) _
  have hu : A ≤ (2*ρ)^5 := by
    rw [mul_pow]
    linarith only [hb,hρ,le_self_pow₀ hρ (by decide : (5:ℕ) ≠ 0)]
  have hh := log_le_log (zero_lt_one.trans_le hA) hu
  rw [log_pow] at hh
  norm_num at hh
  exact hh

private theorem depth_le_log (i : ℕ) : (i:ℝ) ≤ 2 * log (2*(2:ℝ)^i) := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
  rw [log_inv] at h
  have hh : 1/2 ≤ log (2:ℝ) := by linarith
  rw [log_mul (by norm_num) (by positivity),log_pow]
  linarith only [hh,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) i)]

theorem refinement_small (hρ : ρ = (2:ℝ)^i) (hl : 1 ≤ log (2*ρ))
    (hA : 1 ≤ A) (ha : log A ≤ 5*log (2*ρ))
    (he : 48 * √(√ρ * log (2*ρ)^4) * log (2*ρ)^2 ≤ ρ^(1/3:ℝ)) :
    let B := √ρ * log (2*ρ)^4
    (i:ℝ) * ((√(B + 1) + 1) * (1 + i + log A)) ≤ ρ^(1/3:ℝ) := by
  intro B
  have hr : 1 ≤ ρ := by rw [hρ]; exact one_le_pow₀ (by norm_num)
  have hi : (i:ℝ) ≤ 2 * log (2*ρ) := by rw [hρ]; exact depth_le_log i
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hr) (one_le_pow₀ hl)
  have hb : √(B+1) + 1 ≤ 3 * √B := by
    have hh : √(B+1) ≤ 2*√B := by
      refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
      rw [mul_pow,sq_sqrt (zero_le_one.trans hB)]
      linarith
    linarith only [hh,Real.one_le_sqrt.mpr hB]
  have hc : 1 + (i:ℝ) + log A ≤ 8*log (2*ρ) := by linarith only [hl,hi,ha]
  have hd := log_nonneg hA
  refine (mul_le_mul hi (mul_le_mul hb hc (by positivity) (by positivity)) (by positivity)
    (by positivity)).trans ?_
  refine le_trans (b := 48 * √B * log (2*ρ)^2) (le_of_eq (by ring)) he

theorem eventually_refinement_small :
    ∀ᶠ ρ : ℝ in atTop, 48 * √(√ρ * log (2*ρ)^4) * log (2*ρ)^2 ≤ ρ^(1/3:ℝ) := by
  filter_upwards [eventually_ge_atTop 1,
    (ScanBudget.sqrt_base_littleO 2).bound (show 0 < (1:ℝ)/48 by norm_num)] with ρ hρ h
  have h₀ := zero_le_one.trans hρ
  rw [Real.rpow_two,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity :
    0 ≤ √(√ρ * log (2*ρ)^4) * log (2*ρ)^2),abs_of_nonneg (by positivity)] at h
  linarith only [h]

end KiwiLean.P5a.SparseReplay
