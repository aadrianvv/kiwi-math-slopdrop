import KiwiLean.R007.MiddleScale

/-! # The accumulated middle-block loss is independent of the number of main scales -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Middle
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset
open scoped ENNReal NNReal Classical Topology

variable {N j n : ℕ} {K : ℝ}

theorem resize (ht : 4 ≤ Rate.time j) (N : ℕ) :
    2*exp (Rate.time j/4)*√(start N j:ℝ) ≤ √(finish N j:ℝ) := by
  apply le_trans _ (sqrt_le_sqrt (Nat.cast_le.mpr
    (show penultimate N j ≤ finish N j from Nat.le_add_right _ _)))
  rw [penultimate,reach,Nat.cast_mul,sqrt_mul (Nat.cast_nonneg _),mul_comm (√(start N j:ℝ))]
  apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
  push_cast
  rw [←Rate.exp_time,sqrt_eq_rpow,←exp_mul,show Rate.time j*(1/2) =
    Rate.time j/4 + Rate.time j/4 by ring,exp_add]
  exact mul_le_mul_of_nonneg_right
    (le_trans (by linarith) (add_one_le_exp _)) (exp_pos _).le

theorem prepared (_hk : 0 ≤ K) :
    ∀ᶠ j : ℕ in atTop, 4 ≤ Rate.time j ∧ ceiling 0 ≤ √(start N j:ℝ) ∧
      ceiling K ≤ √(penultimate N j:ℝ) := by
  have ht := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (start_large N))
  filter_upwards [Rate.time_large.eventually_ge_atTop 4,ht.eventually_ge_atTop (ceiling 0),
    ht.eventually_ge_atTop (ceiling K)] with j h1 h2 h3
  exact ⟨h1,h2,h3.trans (sqrt_le_sqrt (Nat.cast_le.mpr (reach_ge (start_pos N j) j)))⟩

theorem aligned {K : ℝ} (hk : 0 ≤ K) (ht : 4 ≤ Rate.time j)
    (hc : ceiling 0 ≤ √(start N j:ℝ)) (hc' : ceiling K ≤ √(penultimate N j:ℝ))
    (hf : (finish N j:ℝ) ≤ temperature n) (x : ℝ) :
    startPrice n (start N j) (exp (Rate.time j/4)) x ^ 2 *
      exp (-(2*fee 0*j)) * exp (-(2*fee K)) ≤
      price (temperature_pos n) (finish N j) K (window*√(finish N j:ℝ)) := by
  let R := 2*exp (Rate.time j/4)*√(start N j:ℝ)
  let d := penultimate N j
  have hM := temperature_pos n
  have hp := start_pos N j
  have hd : 0 < d := reach_pos hp j
  have hh : (2:ℝ)*d ≤ temperature n := by
    change ((d+d:ℕ):ℝ) ≤ _ at hf
    rw [Nat.cast_add] at hf
    linarith
  have h' := extend_price hM hp hc R j ((Nat.cast_le.mpr (Nat.le_add_right d d)).trans hf)
  apply (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (seed n _ hp _ x) (exp_pos _).le).trans h') (exp_pos _).le).trans
  apply (next_price hM hd hh hk hc' _).trans
  apply monotone_price
  apply (budget_next _ _).trans
  have hR : R ≤ √(finish N j:ℝ) := resize ht N
  change R+3*tolerance*√(finish N j:ℝ) ≤ _
  linarith only [hR,mul_le_mul_of_nonneg_right window_large (sqrt_nonneg (finish N j:ℝ))]

def penalty := 2+fee 0/log 2

theorem penalty_pos : 0 < penalty := by
  have := Rate.log_two_pos
  have := allowance_pos
  have := amplitude_pos le_rfl
  have := log_pos (by norm_num : (1:ℝ) < 4)
  unfold penalty fee blockFee
  positivity

theorem ordered_price {θ D E : ℝ} (hθ : 0 < θ) (hD : 0 < D)
    (pref : StationaryPrefactor θ D) (he : θ < E) (hN : 0 < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      C * exp (-(2*(E*N+penalty)*Rate.time (pick N n))) ≤ (orderedProbability n).toReal := by
  obtain ⟨Q,hq,hQ⟩ := cover N
  have hk := margin_nonneg hq
  let K := margin Q
  refine ⟨exp (-(2*fee K))/(409600^2*64),by positivity,?_⟩
  have hl := pick_large N
  filter_upwards [finish_fit N,exact_lower,hl.eventually (prepared hk (N:=N)),
    hl.eventually (Rate.start_lower hθ hD pref he hN)] with n hf hn hp hs
  let j := pick N n
  have hm := start_pos N j
  have hd : 0 < penultimate N j := reach_pos hm j
  have hu : 0 < finish N j := Nat.add_pos_left hd _
  have ht := hf.1.trans (Rate.available_le n)
  have hc : (start N j:ℝ) ≤ temperature n := (Nat.cast_le.mpr
    ((reach_ge hm j).trans (Nat.le_add_right (penultimate N j) _))).trans ht
  have hc' : (2:ℝ)^Rate.span N j ≤ temperature n := by
    unfold start at hc
    push_cast at hc
    exact hc
  have hb := (hs n hc').2
  have hv := aligned hk hp.1 hp.2.1 hp.2.2 ht (Rate.buffer (temperature n) N j/2)
  apply le_trans _ (hn hu hf.1 hf.2 hq (hQ n).1 (hQ n).2)
  apply le_trans _ (div_le_div_of_nonneg_right hv (by norm_num))
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hb 2) (exp_pos _).le) (exp_pos _).le) (by norm_num))
  have he' : -(2*(E*N+penalty)*Rate.time j) =
      2*(-((E*N+2)*Rate.time j)) + -(2*fee 0*j) := by
    unfold penalty Rate.time
    have := Rate.log_two_pos
    field_simp
    ring
  change exp (-(2*fee K))/(409600^2*64) * exp (-(2*(E*N+penalty)*Rate.time j)) ≤ _
  rw [he',exp_add,show (2:ℝ)*(-((E*N+2)*Rate.time j)) =
    -((E*N+2)*Rate.time j) + -((E*N+2)*Rate.time j) by ring,exp_add]
  unfold j K
  exact le_of_eq (by ring)

#print axioms ordered_price
end KiwiLean.R007.Switch.Low.Middle
