import KiwiLean.R199.LogStairs

/-!
# R199: comparing a discrete prime-power average and a logarithmic integral

For the divisor model, taking absolute values cannot increase total
jump variation. Both the integrated and the prime-power weighted floor
errors cost at most an absolute multiple of the reciprocal kernel mass.
-/

namespace KiwiLean.R199.Sign

open Finset MeasureTheory Real LogStairs
open ArithmeticFunction (vonMangoldt_nonneg)
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

variable (h : Sign)

theorem stair_integrable {X : ℝ} (hx : 1 ≤ X) (c : ℕ → ℝ) :
    IntervalIntegrable (fun t => stairs c (exp t) / exp t) volume 0 (log X) := by
  have hc : Continuous (fun t : ℝ => (exp t)⁻¹) :=
    continuous_exp.inv₀ (fun t => (exp_pos t).ne')
  simpa only [div_eq_mul_inv] using LogStairs.integrable hx c
    (hc.intervalIntegrable (μ := volume) 0 (log X))

theorem avg_exp_integrable {X : ℝ} (hx : 1 ≤ X) :
    IntervalIntegrable (fun t => h.avg (exp t)) volume 0 (log X) :=
  stair_integrable hx h.value

theorem profile_exp_integrable {X : ℝ} (hx : 1 ≤ X) :
    IntervalIntegrable (fun t => h.profile (exp t)) volume 0 (log X) := by
  simpa only [mul_one,profile,stairs] using
    LogStairs.integrable hx (fun d => h.kernel d / d)
      (g := fun _ => 1) intervalIntegrable_const

theorem profile_integral_error {X : ℝ} (hx : 1 ≤ X) :
    (∫ t in 0..log X, |h.profile (exp t)|) ≤
      (∫ t in 0..log X, |h.avg (exp t)|) + h.cost X := by
  have ha := (h.avg_exp_integrable hx).abs
  have hp := (h.profile_exp_integrable hx).abs
  have hi := stair_integrable hx h.major
  have cmp (t : ℝ) (_ht : t ∈ Set.Icc 0 (log X)) :
      |h.profile (exp t)| ≤ |h.avg (exp t)| + stairs h.major (exp t) / exp t := by
    have e := h.avg_profile_diff (exp_pos t)
    rw [abs_sub_comm] at e
    exact sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans e)
  refine (intervalIntegral.integral_mono_on (log_nonneg hx) hp (ha.add hi) cmp).trans ?_
  rw [intervalIntegral.integral_add ha hi,inverted_integral hx]
  apply add_le_add_right
  refine sum_le_sum fun d _ => ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by have := zero_lt_one.trans_le hx; positivity))
    (h.major_nonneg d)

private def jump (d : ℕ) := |h.profile d| - |h.profile (d-1:ℕ)|

private theorem abs_stairs (X : ℝ) : |h.profile X| = stairs h.jump X := by
  have he : |h.profile X| = |h.profile ⌊X⌋₊| := by simp [profile]
  rw [he,stairs,segment,← Ico_add_one_right_eq_Icc,← sum_Ico_add' _ 0 ⌊X⌋₊ 1]
  simp only [jump,Nat.add_sub_cancel]
  rw [sum_Ico_sub (fun n : ℕ => |h.profile n|) (Nat.zero_le _)]
  simp [profile,segment]

private theorem jump_bound {d : ℕ} (hd : 1 ≤ d) : |h.jump d| ≤ h.major d / d := by
  have he : segment d = insert d (segment (d-1)) := by
    ext x; simp only [segment,mem_Icc,mem_insert]; omega
  have out : d ∉ segment (d-1) := by simp only [segment,mem_Icc]; omega
  have step : h.profile d - h.profile (d-1:ℕ) = h.kernel d / d := by
    rw [profile,profile,Nat.floor_natCast,Nat.floor_natCast,he,sum_insert out,add_sub_cancel_right]
  unfold jump
  refine (abs_abs_sub_abs_le _ _).trans_eq ?_
  rw [step,abs_div,abs_kernel,abs_of_nonneg (Nat.cast_nonneg d)]

theorem profile_discrete {X : ℝ} (hx : 1 ≤ X) :
    (∑ m ∈ segment ⌊X⌋₊, Λ m / (m:ℝ) * |h.profile (X/m)|) ≤
      (∫ t in 0..log X, |h.profile (exp t)|) + 7*h.cost X := by
  simp_rw [h.abs_stairs]
  apply sub_le_iff_le_add'.mp
  refine le_trans (abs_le.mp (mangoldt_average hx h.jump)).2 ?_
  exact mul_le_mul_of_nonneg_left (sum_le_sum
    fun _ hd => h.jump_bound (mem_Icc.mp hd).1) (by norm_num)

private theorem full_discrete {X : ℝ} (hx : 1 ≤ X) :
    (∑ m ∈ segment ⌊X⌋₊, Λ m * h.full (X/m)) ≤ 7 * X * h.cost X := by
  change (∑ m ∈ segment ⌊X⌋₊, Λ m * stairs h.major (X/m)) ≤ _
  rw [discrete hx h.major (fun m => Λ m),cost,mul_sum]
  apply sum_le_sum
  intro d _
  have := zero_lt_one.trans_le hx
  exact (mul_le_mul_of_nonneg_left (psi_bound (show 0 ≤ X/d by positivity))
    (h.major_nonneg d)).trans_eq (by ring)

theorem avg_discrete {X : ℝ} (hx : 1 ≤ X) :
    (∑ m ∈ segment ⌊X⌋₊, Λ m / (m:ℝ) * |h.avg (X/m)|) ≤
      (∫ t in 0..log X, |h.avg (exp t)|) + 15*h.cost X := by
  have xp := zero_lt_one.trans_le hx
  have ev (m : ℕ) (hm : m ∈ segment ⌊X⌋₊) :
      Λ m / (m:ℝ) * |h.avg (X/m)| ≤
        Λ m / (m:ℝ) * |h.profile (X/m)| + Λ m * h.full (X/m)/X := by
    have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m from (mem_Icc.mp hm).1)
    have hdiff := (abs_sub_abs_le_abs_sub _ _).trans (h.avg_profile_diff (div_pos xp mp))
    have mult := mul_le_mul_of_nonneg_left hdiff (div_nonneg (vonMangoldt_nonneg (n := m)) mp.le)
    rw [mul_sub] at mult
    rw [show Λ m * h.full (X/m)/X = Λ m / m * (h.full (X/m) / (X/m)) by field_simp]
    linarith
  apply (sum_le_sum ev).trans
  rw [sum_add_distrib,← sum_div]
  have hfull := (div_le_iff₀ xp).mpr
    (show (∑ m ∈ segment ⌊X⌋₊, Λ m * h.full (X/m)) ≤ 7 * h.cost X * X by
      linarith [h.full_discrete hx])
  linarith [h.profile_discrete hx,h.profile_integral_error hx]

end
end KiwiLean.R199.Sign
