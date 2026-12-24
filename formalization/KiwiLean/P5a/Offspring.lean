module
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
@[expose] public section

/-!
# Critical geometric branching for the walk forest

The number of descendants of a single root at generation `a` has generating
function obtained by iterating the geometric generating function. The closed
form permits summing the actual probability series, including at arguments
slightly larger than one. All moments below are centered at one.
-/

noncomputable section

namespace KiwiLean.P5a

/-- The number of children before the first return has probabilities
`(1/2)^(j+1)`. -/
def offspringPGF (z : ℝ) : ℝ := 1 / (2 - z)

/-- The generating function after `a` iterations of critical branching. -/
def generationPGF (a : ℕ) (z : ℝ) : ℝ := 1 - (1 - z) / (1 + a * (1 - z))

/-- The fractional-linear iterate, valid up to its first positive pole. -/
theorem iterate_offspringPGF (a : ℕ) (z : ℝ) (h : 0 < 1 + a * (1 - z)) :
    offspringPGF^[a] z = generationPGF a z := by
  induction a with
  | zero => simp [generationPGF]
  | succ a ih =>
    rw [Nat.cast_succ] at h
    have ha : 0 < 1 + a * (1 - z) := by
      by_cases hz : z ≤ 1
      · exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by positivity) (sub_nonneg.mpr hz))
      · linarith
    rw [Function.iterate_succ_apply', ih ha]
    unfold generationPGF offspringPGF
    rw [Nat.cast_succ]
    have he : 2 - (1 - (1 - z) / (1 + a * (1 - z))) =
        (1 + (a + 1 : ℝ) * (1 - z)) / (1 + a * (1 - z)) := by
      rw [mul_comm (a : ℝ)] at ha
      field_simp [ha.ne']
      ring
    rw [he]
    field_simp [h.ne', ha.ne']
    ring

/-- Probability of `j` descendants at distance `a`. Conditional on survival,
the positive population is geometric with success probability `1/(a+1)`. -/
def generationMass (a : ℕ) : ℕ → ℝ
  | 0 => a / (a + 1 : ℝ)
  | j + 1 => (a / (a + 1 : ℝ)) ^ j / (a + 1 : ℝ) ^ 2

theorem generationMass_nonneg (a j : ℕ) : 0 ≤ generationMass a j := by
  cases j <;> simp only [generationMass] <;> positivity

theorem generationMass_one (j : ℕ) : generationMass 1 j = (1 / 2 : ℝ) ^ (j + 1) := by
  cases j with
  | zero => norm_num [generationMass]
  | succ j => norm_num [generationMass, pow_succ]; ring

theorem hasSum_generationPGF (a : ℕ) (z : ℝ) (hz : 0 ≤ z) (h : 0 < 1 + a * (1 - z)) :
    HasSum (fun j => generationMass a j * z ^ j) (generationPGF a z) := by
  have hr : a / (a + 1 : ℝ) * z < 1 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  have hs := (hasSum_geometric_of_lt_one (by positivity) hr).mul_left (z / (a + 1 : ℝ) ^ 2)
  apply (hasSum_nat_add_iff' 1).mp
  rw [Finset.sum_range_one, generationMass, pow_zero, mul_one]
  have he : 1 - a / (a + 1 : ℝ) * z = (1 + a * (1 - z)) / (a + 1 : ℝ) := by
    field_simp
    ring
  have hv : generationPGF a z - a / (a + 1 : ℝ) =
      z / (a + 1 : ℝ) ^ 2 * (1 - a / (a + 1 : ℝ) * z)⁻¹ := by
    rw [he]
    unfold generationPGF
    rw [mul_comm (a : ℝ)] at h
    field_simp [h.ne']
    ring
  rw [hv]
  refine hs.congr_fun fun j => ?_
  rw [generationMass, pow_succ, mul_pow]
  ring

theorem hasSum_generationMass (a : ℕ) : HasSum (generationMass a) 1 := by
  simpa [generationPGF] using hasSum_generationPGF a 1 zero_le_one (by simp)

theorem hasSum_offspringPGF (z : ℝ) (hz : 0 ≤ z) (h : z < 2) :
    HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * z ^ j) (offspringPGF z) := by
  have hp : 0 < 1 + (↑(1 : ℕ) : ℝ) * (1 - z) := by norm_num; linarith
  have hs := hasSum_generationPGF 1 z hz hp
  rw [← iterate_offspringPGF 1 z hp, Function.iterate_one] at hs
  simpa only [generationMass_one] using hs

private theorem generationRatio_norm (a : ℕ) : ‖a / (a + 1 : ℝ)‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
  linarith

private theorem one_sub_generationRatio (a : ℕ) :
    1 - a / (a + 1 : ℝ) = 1 / (a + 1 : ℝ) := by
  field_simp
  ring

/-- Peel off the extinction atom. On the positive part the centered variable
ranges from zero upwards, so its moments are ordinary geometric power sums. -/
private theorem centeredMoment_of_geometric (a k : ℕ) {s t : ℝ}
    (hs : HasSum (fun j : ℕ => (j : ℝ) ^ k * (a / (a + 1 : ℝ)) ^ j) s)
    (ht : t = s / (a + 1 : ℝ) ^ 2 + a / (a + 1 : ℝ) * (-1) ^ k) :
    HasSum (fun j => generationMass a j * (j - 1 : ℝ) ^ k) t := by
  subst t
  apply (hasSum_nat_add_iff' 1).mp
  rw [Finset.sum_range_one, generationMass, Nat.cast_zero, zero_sub, add_sub_cancel_right]
  refine (hs.div_const ((a + 1 : ℝ) ^ 2)).congr_fun fun j => ?_
  rw [generationMass, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  ring

theorem hasSum_generation_centered (a : ℕ) :
    HasSum (fun j => generationMass a j * (j - 1 : ℝ)) 0 := by
  have hs := hasSum_coe_mul_geometric_of_norm_lt_one (generationRatio_norm a)
  have hm : HasSum (fun j => generationMass a j * (j - 1 : ℝ) ^ 1) 0 := by
    apply centeredMoment_of_geometric a 1 (by simpa only [pow_one] using hs :
      HasSum _ (a / (a + 1 : ℝ) / (1 - a / (a + 1 : ℝ)) ^ 2))
    rw [one_sub_generationRatio]
    field_simp
    ring
  simpa only [pow_one] using hm

theorem hasSum_generation_mean (a : ℕ) :
    HasSum (fun j => generationMass a j * j) 1 := by
  have hs := (hasSum_generation_centered a).add (hasSum_generationMass a)
  rw [zero_add] at hs
  exact hs.congr_fun fun j => by ring

theorem hasSum_generation_variance (a : ℕ) :
    HasSum (fun j => generationMass a j * (j - 1 : ℝ) ^ 2) (2 * a : ℝ) := by
  apply centeredMoment_of_geometric a 2
    (hasSum_sq_mul_geometric_of_norm_lt_one (generationRatio_norm a))
  rw [one_sub_generationRatio]
  field_simp
  ring

theorem hasSum_generation_fourth (a : ℕ) :
    HasSum (fun j => generationMass a j * (j - 1 : ℝ) ^ 4)
      (2 * a + 12 * (a : ℝ) ^ 2 + 24 * (a : ℝ) ^ 3) := by
  apply centeredMoment_of_geometric a 4
    (hasSum_pow_mul_geometric_of_norm_lt_one 4 (generationRatio_norm a))
  rw [one_sub_generationRatio]
  norm_num [Finset.sum_range_succ, Nat.stirlingSecond, Nat.factorial]
  field_simp
  ring

theorem generation_fourth_le (a : ℕ) :
    ∑' j, generationMass a j * (j - 1 : ℝ) ^ 4 ≤ 38 * (a : ℝ) ^ 3 := by
  rw [(hasSum_generation_fourth a).tsum_eq]
  by_cases ha : a = 0
  · simp [ha]
  have h1 : 1 ≤ (a : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ha
  have h2 : (a : ℝ) ≤ (a : ℝ) ^ 2 := by nlinarith
  have h3 : (a : ℝ) ^ 2 ≤ (a : ℝ) ^ 3 := by nlinarith
  linarith

open Real

/-- Exact centered exponential moment on the whole interval of convergence. -/
theorem hasSum_generation_mgf (a : ℕ) (t : ℝ) (h : 0 < 1 + a * (1 - exp t)) :
    HasSum (fun j => generationMass a j * exp (t * (j - 1 : ℝ)))
      (1 + a * (exp t - 1) ^ 2 / (exp t * (1 + a * (1 - exp t)))) := by
  have hs := (hasSum_generationPGF a (exp t) (exp_pos t).le h).div_const (exp t)
  have he : 1 + a * (exp t - 1) ^ 2 / (exp t * (1 + a * (1 - exp t))) =
      generationPGF a (exp t) / exp t := by
    unfold generationPGF
    have h' := h
    rw [mul_comm (a : ℝ)] at h'
    field_simp [h.ne', h'.ne']
    ring
  rw [he]
  refine hs.congr_fun fun j => ?_
  rw [mul_sub, mul_one, exp_sub, mul_comm t, exp_nat_mul, mul_div_assoc]

/-- The denominator in the centered mgf stays uniformly away from zero for
`|t| ≤ 1/(4a)`. This version also supplies convergence of the exponential sum. -/
theorem generation_mgf_bounds (a : ℕ) (ha : 1 ≤ a) (t : ℝ)
    (ht : |t| ≤ 1 / (4 * a : ℝ)) :
    Summable (fun j => generationMass a j * exp (t * (j - 1 : ℝ))) ∧
    1 ≤ ∑' j, generationMass a j * exp (t * (j - 1 : ℝ)) ∧
    ∑' j, generationMass a j * exp (t * (j - 1 : ℝ)) ≤ 1 + 16 * a * t ^ 2 := by
  have ha' : 1 ≤ (a : ℝ) := by exact_mod_cast ha
  have hat : |t| * (4 * a : ℝ) ≤ 1 := (le_div_iff₀ (by positivity)).mp ht
  have ht' : |t| ≤ 1 / 4 := by nlinarith [abs_nonneg t]
  have he := abs_exp_sub_one_le (x := t) (by linarith)
  have hd : 1 / 2 ≤ 1 + a * (1 - exp t) := by
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp he).2 (Nat.cast_nonneg (α := ℝ) a)]
  have hx : 1 / 2 ≤ exp t := by linarith [(abs_le.mp he).1]
  have hden : 1 / 4 ≤ exp t * (1 + a * (1 - exp t)) := by nlinarith
  have hs := hasSum_generation_mgf a t (by linarith)
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq]
  have hp : 0 < exp t * (1 + a * (1 - exp t)) := by linarith
  constructor
  · exact le_add_of_nonneg_right (div_nonneg (by positivity) hp.le)
  · apply add_le_add_right
    rw [div_le_iff₀ hp]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs, mul_pow, sq_abs] at hsq
    linarith [mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) a),
      mul_le_mul_of_nonneg_left hden (show 0 ≤ 16 * a * t ^ 2 by positivity)]

/-- Logarithmic moment generating function estimate used for the stopped row
sums of the forest splitting algorithm. -/
theorem generation_log_mgf_le (a : ℕ) (ha : 1 ≤ a) (t : ℝ)
    (ht : |t| ≤ 1 / (4 * a : ℝ)) :
    log (∑' j, generationMass a j * exp (t * (j - 1 : ℝ))) ≤ 16 * a * t ^ 2 := by
  obtain ⟨_, hl, hu⟩ := generation_mgf_bounds a ha t ht
  exact (log_le_sub_one_of_pos (lt_of_lt_of_le one_pos hl)).trans (by linarith)

end KiwiLean.P5a
