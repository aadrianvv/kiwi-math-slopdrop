import KiwiLean.R007.StartCharge

/-! # Fitting one additional scale for the unobserved packet -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Rate
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier
open scoped ENNReal NNReal Classical Topology

theorem available_le (n : ℕ) : available n ≤ temperature n :=
  (half_le_self (mul_pos cut_pos (temperature_pos n)).le).trans
    (mul_le_of_le_one_left (temperature_pos n).le cut_le_one)

theorem span_grow (N j : ℕ) : (2:ℝ)^span N j ≤ (2:ℝ)^span (N+1) j := by
  rw [span_eq,span_eq,exp_le_exp]
  apply mul_le_mul_of_nonneg_right _ (time_nonneg _)
  push_cast
  linarith

theorem charge_room (N : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ {M : ℝ}, (2:ℝ)^span (N+1) j ≤ M →
      exp (time j / 4)*√((2:ℝ)^span N j) ≤ tol*√M := by
  filter_upwards [((exp_decay (by norm_num : (0:ℝ) < 1/4)).comp time_large).eventually
    (gt_mem_nhds tol_pos)] with j hj
  intro M hm
  apply le_trans _ (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hm) tol_pos.le)
  rw [span_eq,span_eq,sqrt_eq_rpow,sqrt_eq_rpow,←exp_mul,←exp_mul,←exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right hj.le (exp_pos _).le)
  simp only [Function.comp_apply,←exp_add,Nat.cast_succ]
  exact le_of_eq (by ring_nf)

theorem buffer_room (N : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ n : ℕ, 1 ≤ temperature n → (2:ℝ)^span N j ≤ temperature n →
      let x := buffer (temperature n) N j / 2
      2 ≤ x ∧ maxSide*temperature n ≤ x ∧ 2*x ≤ originalScale n := by
  filter_upwards [time_large.eventually_ge_atTop (max 8 (32*maxSide)),
    time_large.eventually_ge_atTop 64] with j hj hj'
  intro n hn hm x
  have ht := temperature_pos n
  have hl : (2+maxSide)*temperature n ≤ x := by
    unfold x buffer
    rw [mul_assoc,span_eq,sqrt_eq_rpow,←exp_mul,←exp_add,mul_comm (2+maxSide),
      le_div_iff₀ (by norm_num),le_div_iff₀ (by norm_num),mul_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ht.le
    apply le_trans _ (add_one_le_exp _)
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (time_nonneg j),(le_max_right _ _).trans hj]
  refine ⟨?_,?_,?_⟩
  · nlinarith [mul_pos maxSide_pos ht]
  · nlinarith
  unfold x
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact (buffer_bounds ht N j ((le_max_left _ _).trans hj)).2.1.trans
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hm) ht.le)

def outerCost (N : ℕ) := 2/sideCut * exp (((N:ℝ)+3)*log 2)
theorem outer_pos (N : ℕ) : 0 < outerCost N := mul_pos
  (div_pos (by norm_num) cut_pos) (exp_pos _)

theorem buffer_price (N n : ℕ) :
    let j := chosen (N+1) n
    let x := buffer (temperature n) N j / 2
    exp (-(5/4*time j)) / (512*amp*√(outerCost N)) ≤ x / (128*(amp*originalScale n)) := by
  intro j x
  have ht := temperature_pos n
  have ho := outer_pos N
  have ha := amp_pos
  have h : temperature n ≤ outerCost N * exp (((N:ℝ)+3)*time j) := by
    have hh := temperature_cover (N+1) n
    rw [Nat.cast_succ,show (N:ℝ)+1+2 = N+3 by ring] at hh
    exact hh
  have hs := scale_pos_of_integer n
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  unfold originalScale
  apply le_trans (b := exp (-(5/4*time j)) *
    (128*(amp*(temperature n*√(outerCost N * exp (((N:ℝ)+3)*time j)))))) ?_ ?_
  · gcongr
  rw [sqrt_mul ho.le,sqrt_eq_rpow (exp _),←exp_mul]
  unfold x buffer
  rw [span_eq,sqrt_eq_rpow (exp _),←exp_mul]
  rw [show -(5/4*time j) = (((N:ℝ)+2)*time j*(1/2)+ -3*time j/4)
    - (((N:ℝ)+3)*time j*(1/2)) by ring,exp_sub,exp_add]
  exact le_of_eq (by field_simp; ring)

#print axioms buffer_room
#print axioms buffer_price
end KiwiLean.R007.Switch.Low.Rate
