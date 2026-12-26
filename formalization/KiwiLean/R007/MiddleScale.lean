import KiwiLean.R007.MiddleProduct

/-! # Choosing the end of the dyadic sequence at a small fixed fraction of the temperature -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Middle
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset Rate
open scoped ENNReal NNReal Classical Topology

def portion := min (sideCut/4) (tol^2/(2*window^2))
def start (N j : ℕ) : ℕ := 2^span N j
def penultimate (N j : ℕ) := reach (start N j) j
def finish (N j : ℕ) := penultimate N j + penultimate N j
def pick (N n : ℕ) := ⌊log (portion*temperature n) / (((N:ℝ)+3)*log 2)⌋₊

theorem portion_pos : 0 < portion := by
  have := cut_pos
  have := tol_pos
  have := window_pos
  unfold portion
  positivity

theorem pick_large (N : ℕ) : Tendsto (pick N) atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((Real.tendsto_log_atTop.comp (temperature_large.const_mul_atTop portion_pos)).atTop_div_const
      (mul_pos (by positivity : 0 < (N:ℝ)+3) log_two_pos))

theorem start_pos (N j : ℕ) : 0 < start N j := by unfold start; positivity
theorem start_large (N : ℕ) : Tendsto (start N) atTop atTop := by
  apply tendsto_atTop_mono _ (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))
  intro j
  exact Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_left j (by omega : 0 < N+2))

theorem penultimate_eq (N j : ℕ) :
    (penultimate N j:ℝ) = exp (((N:ℝ)+3)*time j) := by
  unfold penultimate reach start
  push_cast
  rw [span_eq,←exp_time,←exp_add]
  ring_nf

theorem penultimate_fit (N : ℕ) :
    ∀ᶠ n : ℕ in atTop, (penultimate N (pick N n):ℝ) ≤ portion*temperature n := by
  filter_upwards [(temperature_large.const_mul_atTop portion_pos).eventually_ge_atTop 1] with n hn
  have hp := mul_pos (by positivity : 0 < (N:ℝ)+3) log_two_pos
  have h := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg (log_nonneg hn) hp.le))
  rw [penultimate_eq,←le_log_iff_exp_le (mul_pos portion_pos (temperature_pos n)),time,pick]
  exact le_trans (le_of_eq (by ring)) h

theorem finish_fit (N : ℕ) :
    ∀ᶠ n : ℕ in atTop, (finish N (pick N n):ℝ) ≤ available n ∧
      window*√(finish N (pick N n):ℝ) ≤ tol*√(temperature n) := by
  filter_upwards [penultimate_fit N] with n hn
  have hh : (finish N (pick N n):ℝ) ≤ 2*(portion*temperature n) := by
    rw [finish,Nat.cast_add]
    linarith
  have hp := temperature_pos n
  constructor
  · unfold available
    linarith only [hh,mul_le_mul_of_nonneg_right
      (show portion ≤ sideCut/4 from min_le_left ..) hp.le]
  have hw := window_pos
  apply le_of_sq_le_sq _ (mul_nonneg tol_pos.le (sqrt_nonneg _))
  rw [mul_pow,mul_pow,sq_sqrt (Nat.cast_nonneg _),sq_sqrt hp.le]
  have ht := (le_div_iff₀ (by positivity : 0 < 2*window^2)).mp
    (show portion ≤ tol^2/(2*window^2) from min_le_right ..)
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg window),mul_le_mul_of_nonneg_right ht hp.le]

theorem cover (N : ℕ) :
    ∃ Q : ℝ, 1 ≤ Q ∧ ∀ n : ℕ, temperature n ≤ Q*finish N (pick N n) ∧
      maxSide*temperature n ≤ Q*finish N (pick N n) := by
  let c := exp (((N:ℝ)+3)*log 2) / portion
  refine ⟨max 1 (max c (maxSide*c)),le_max_left ..,?_⟩
  intro n
  have hp := mul_pos (by positivity : 0 < (N:ℝ)+3) log_two_pos
  have ho := portion_pos
  have h := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (log (portion*temperature n) /
    (((N:ℝ)+3)*log 2)))
  have ht : portion*temperature n ≤ exp (((N:ℝ)+3)*log 2 + ((N:ℝ)+3)*time (pick N n)) := by
    rw [←log_le_iff_le_exp (mul_pos ho (temperature_pos n)),time,pick]
    exact h.le.trans_eq (by ring)
  have hc : temperature n ≤ c * finish N (pick N n) := by
    rw [exp_add,←penultimate_eq] at ht
    unfold c finish
    rw [Nat.cast_add,div_mul_eq_mul_div,le_div_iff₀ ho]
    nlinarith only [ht,mul_pos ho (temperature_pos n)]
  refine ⟨hc.trans (mul_le_mul_of_nonneg_right
    ((le_max_left ..).trans (le_max_right ..)) (by positivity)),?_⟩
  apply (mul_le_mul_of_nonneg_left hc maxSide_pos.le).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) (by positivity)

#print axioms finish_fit
#print axioms cover
end KiwiLean.R007.Switch.Low.Middle
