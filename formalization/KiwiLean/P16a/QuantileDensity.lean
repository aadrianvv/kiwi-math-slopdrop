module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Density and collision estimates for a box of large prime choices. -/

@[expose] public section
namespace KiwiLean.P16a
open Filter Real

private lemma quantile_density_cost {L J D : ℝ} {h : ℕ} (hL : 0 < L)
    (he : J = log L) (hJ : 4 ≤ J) (hD : D ≤ J) (hh : (h:ℝ) ≤ J) :
    exp (-(J^3)) * (4*L)^h * (4*L^D) ≤ 1 := by
  have hp : 0 < J := by linarith
  have hc : log 4 ≤ J := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4),hJ]
  have h₁ : (h:ℝ) * (log 4 + J) ≤ J * (2*J) :=
    mul_le_mul hh (by linarith) (add_nonneg (log_nonneg (by norm_num)) hp.le) (by positivity)
  have h₂ : log 4 + D*J ≤ 2*J^2 := by
    linarith only [hc,mul_le_mul_of_nonneg_right hD hp.le,
      mul_le_mul_of_nonneg_right hJ hp.le,hp]
  rw [← log_le_log_iff (by positivity) zero_lt_one,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_exp, log_pow, log_mul (by positivity) hL.ne', log_mul (by positivity) (by positivity),
    log_rpow hL, log_one, ← he]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hJ (sq_nonneg J)]

private lemma quantile_density_collision {J : ℝ} {h s : ℕ} (hJ : 4 ≤ J)
    (hh : (h:ℝ) ≤ J) (hs : (s:ℝ) ≤ J) (hk : ((s^h:ℕ):ℝ) ≤ J^2) :
    (h:ℝ) * (s:ℝ)^2 < exp (-(J^3))^(s^h) * (exp (J^6)/2) := by
  have hp : 0 < J := by linarith
  have hu : (h:ℝ) * (s:ℝ)^2 ≤ J^3 := by
    rw [show J^3 = J*J^2 by ring]
    exact mul_le_mul hh (pow_le_pow_left₀ (by positivity) hs _) (by positivity) hp.le
  rw [← exp_nat_mul,← mul_div_assoc,← exp_add,lt_div_iff₀ (by norm_num)]
  refine lt_of_lt_of_le ?_ (add_one_le_exp _)
  linarith only [hu,mul_le_mul_of_nonneg_right hk (pow_pos hp 3).le,
    mul_le_mul_of_nonneg_right hJ (pow_pos hp 5).le,
    pow_le_pow_right₀ (by linarith : 1 ≤ J) (by decide : 3 ≤ 5),pow_pos hp 5]

/-- The box density can be as small as exp(-J³) and still overcome the
probability of repeated entries for all box volumes at most J². -/
theorem quantile_density {D : ℝ} (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ h s : ℕ,
      let L := Real.log n
      let J := Real.log L
      let δ := Real.exp (-(J^3))
      (h:ℝ) ≤ J → (s:ℝ) ≤ J → ((s^h:ℕ):ℝ) ≤ J^2 →
      δ * (4*L)^h * n ≤ (n:ℝ)/(4*L^D) ∧
        (h:ℝ) * (s:ℝ)^2 < δ^(s^h) * (Real.exp (J^6)/2) := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hj := tendsto_log_atTop.comp hl
  filter_upwards [hl.eventually_gt_atTop 0,hj.eventually_ge_atTop (4+D)] with n hL hJ
  intro h s L J δ hh hs hk
  change 0 < L at hL
  change 4 + D ≤ J at hJ
  have h₁ : 4 ≤ J := by linarith
  refine ⟨?_,quantile_density_collision h₁ hh hs hk⟩
  rw [le_div_iff₀ (by positivity),mul_right_comm _ (n:ℝ)]
  exact (mul_le_mul_of_nonneg_right
    (quantile_density_cost hL (show J = log L from rfl) h₁ (by linarith : D ≤ J) hh)
    (Nat.cast_nonneg n)).trans_eq (one_mul _)

end KiwiLean.P16a
