import KiwiLean.R007.TwinExceptions

/-! # The two-partition estimate on dyadic low sections -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Rate
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset KiwiLean.R007.Switch.Low.Twin
open scoped ENNReal NNReal Classical Topology

def lowTest (n N j : ℕ) :=
  (pairLaw (originalTilt n) (2^span N j)).real
    (lowSurvival (temperature n) (2^span N j) (stop N j)
      (cost*slope N (time j)*√(stop N j:ℝ)))

def endFail (n N j : ℕ) :=
  (pairLaw (originalTilt n) (2^span N j)).real
    (typical (temperature_pos n) (2^span N j) (width (time j)))ᶜ

def slopeFail (j : ℕ) := exp (-(1/16)*exp (time j/2))

theorem enough_room (N : ℕ) :
    ∀ᶠ j : ℕ in atTop, 2 * width (time j) ≤
      cost*(slope N (time j)/4)*√((2:ℝ)^span N j) := by
  filter_upwards [((exp_decay (by norm_num : (0:ℝ) < 95/384)).comp
    time_large).eventually (ge_mem_nhds (show 0 < cost/8 from by have := cost_pos; positivity))]
    with j hj
  rw [span_eq,sqrt_eq_rpow,←exp_mul,width,slope]
  have h := mul_le_mul_of_nonneg_right hj (exp_pos (time j/4)).le
  simp only [Function.comp_apply,←exp_add] at h
  rw [show -(95/384)*time j + time j/4 = time j/384 by ring] at h
  have he : exp (time j/4) =
      exp (-((N:ℝ)/2+3/4)*time j)*exp (((N:ℝ)+2)*time j*(1/2)) := by
    rw [←exp_add]
    ring_nf
  rw [he] at h
  linarith

theorem twin_bound :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ N : ℕ, ∀ᶠ n : ℕ in atTop,
      let j := chosen N n
      (orderedProbability n).toReal ≤
        B*(B*(lowTest n N j ^ 2 + shortCost n) + shortCost n) +
        2*(shortCost n / reservePrice + B*(endFail n N j + shortCost n) + C*slopeFail j) := by
  obtain ⟨B,hb,hb'⟩ := low_array_transfer
  obtain ⟨C,hc,hc'⟩ := partition_price
  refine ⟨B,C,hb,hc,fun N => ?_⟩
  have hl := chosen_large N
  filter_upwards [hb',hc',reserve_large,eventually_gt_atTop (0:ℕ),fit N,
    hl.eventually (slope_small N),hl.eventually (enough_room N)] with n hub huc hh hn hf hs hr
  intro j
  let m := 2^span N j
  have hm : 0 < m := by unfold m; positivity
  have hfit : (m:ℝ) ≤ available n := by unfold m; exact_mod_cast hf
  have ht : fits n m B := hub m hfit
  have ha : 0 ≤ slope N (time j) := (exp_pos _).le
  have hr' : 2*width (time j) ≤ cost*(slope N (time j)/4)*√(m:ℝ) := by
    unfold m
    push_cast
    exact hr
  have he : exp (-((slope N (time j)/4)^2*m)) = slopeFail j := by
    have hu := neg_injective (exp_injective (slope_exp N j))
    unfold slopeFail m
    push_cast
    rw [←hu]
    ring_nf
  have hu := bad_price ht hc huc (short_side hn hfit hh) hm ha hs (width (time j))
  rw [he] at hu
  exact (twin_price hm (cuts N j).2 ha hr').trans
    (add_le_add (crossed_upper hb ht _) (mul_le_mul_of_nonneg_left hu (by norm_num)))

#print axioms twin_bound
end KiwiLean.R007.Switch.Low.Rate
