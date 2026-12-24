import KiwiLean.R552.ReverseBernoulli

/-!
# A finite-difference curvature test

For p in [0,1], the logarithmic drop between the adjacent intervals
[1,1+T] and [1+T,1+2T] is at least p² log(1+T/3) when T≥1.
The growing factor is what excludes a persistent large trial without
passing to a subsequence of analytic functions.
-/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552.Window

variable {s : Multiset ℝ} {T p : ℝ}

lemma trial_growth (hp : 0 ≤ p) (ht : 0 ≤ T) :
    p*T - p^2*T^2 ≤ Real.log (1+p*T) ∧ Real.log (1+p*T) ≤ p*T := by
  constructor
  · have hh := Real.le_log_one_add_of_nonneg (mul_nonneg hp ht)
    refine le_trans ?_ hh
    rw [le_div_iff₀ (by positivity)]
    linarith only [show 0 ≤ p^3*T^3 by positivity,show 0 ≤ p^2*T^2 by positivity]
  · linarith only [Real.log_le_sub_one_of_pos (show 0 < 1+p*T by positivity)]

lemma trial_drop (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 1 ≤ T) :
    p^2 * Real.log (1+T/3) ≤ 2 * Real.log (1+p*T) - Real.log (1+p*(2*T)) := by
  have ht₀ : 0 < T := by linarith
  have he := strictConcaveOn_log_Ioi.concaveOn.2
    (show 1+T/3 ∈ Set.Ioi (0:ℝ) from Set.mem_Ioi.mpr (by positivity))
    (show (1:ℝ) ∈ Set.Ioi (0:ℝ) from Set.mem_Ioi.mpr zero_lt_one)
    (sq_nonneg p) (sub_nonneg.mpr (pow_le_one₀ (n := 2) hp hp')) (by ring)
  simp only [smul_eq_mul,Real.log_one,mul_zero,add_zero] at he
  rw [show p^2*(1+T/3)+(1-p^2)*1 = 1+p^2*(T/3) by ring] at he
  have hr : 1+p^2*(T/3) ≤ (1+p*T)^2 / (1+p*(2*T)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ p^2*T by positivity),
      mul_nonneg (sub_nonneg.mpr hp') (show 0 ≤ p^2*T^2 by positivity)]
  have hh := he.trans (Real.log_le_log (by positivity) hr)
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Nat.cast_ofNat] at hh
  exact hh

def growth (s : Multiset ℝ) (T : ℝ) := Real.log ((law s).eval (1+T))

lemma trial_eval : (trial p).eval (1+T) = 1+p*T := by
  simp [trial]
  ring

lemma law_pos (h : Valid s) (ht : 0 ≤ T) : 0 < (law s).eval (1+T) := by
  induction s using Multiset.induction_on with
  | empty => simp [law]
  | cons p s ih =>
    rw [law_cons,Polynomial.eval_mul,trial_eval]
    exact mul_pos (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg h.head.1 ht)) (ih h.tail)

lemma growth_cons (h : Valid (p ::ₘ s)) (ht : 0 ≤ T) :
    growth (p ::ₘ s) T = Real.log (1+p*T) + growth s T := by
  have hp := h.head.1
  rw [growth,law_cons,Polynomial.eval_mul,trial_eval,
    Real.log_mul (by positivity) (law_pos h.tail ht).ne']
  rfl

theorem growth_bounds (h : Valid s) (ht : 0 ≤ T) :
    center s * T - curvature s * T^2 ≤ growth s T ∧ growth s T ≤ center s * T := by
  induction s using Multiset.induction_on with
  | empty => simp [growth,law,center,curvature]
  | cons p s ih =>
    rw [center_cons,curvature_cons,growth_cons h ht]
    obtain ⟨hl,hu⟩ := trial_growth h.head.1 ht
    obtain ⟨hl',hu'⟩ := ih h.tail
    constructor <;> linarith only [hl,hu,hl',hu']

theorem secant_drop (h : Valid s) (ht : 1 ≤ T) :
    curvature s * Real.log (1+T/3) ≤ 2 * growth s T - growth s (2*T) := by
  induction s using Multiset.induction_on with
  | empty => simp [growth,law,curvature]
  | cons p s ih =>
    rw [curvature_cons,growth_cons h (show 0 ≤ T by linarith),
      growth_cons h (show 0 ≤ 2*T by linarith)]
    linarith only [trial_drop h.head.1 h.head.2 ht,ih h.tail]

#print axioms growth_bounds
#print axioms secant_drop
end KiwiLean.R552.Window
