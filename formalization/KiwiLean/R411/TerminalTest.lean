import KiwiLean.R411.MixedPower

/-! # Two-knot tests for the penultimate derivative in every order -/
namespace KiwiLean.R411.Terminal
open Set Real Spline

variable {n : ℕ}

theorem upper_root_two (hn : 3 ≤ n) :
    ∃ μ : ℝ, 1 ≤ μ ∧ μ^n = 2 ∧ μ-1 ≤ 0.8/n := by
  let μ := Real.exp (Real.log 2/n)
  have hn0 : 0 < n := by omega
  have hm : 1 ≤ μ := Real.one_le_exp_iff.mpr (div_nonneg (Real.log_nonneg (by norm_num)) (by positivity))
  have he : μ^n = 2 := by
    rw [show μ = _ from rfl,←Real.exp_nat_mul,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),
      Real.exp_log (by norm_num)]
  refine ⟨μ,hm,he,?_⟩
  by_cases hu : n ≤ 5
  · rw [sub_le_iff_le_add]
    apply le_of_pow_le_pow_left₀ (by omega : n ≠ 0) (by positivity)
    rw [he]
    interval_cases n <;> norm_num
  have hn' : 6 ≤ (n:ℝ) := by exact_mod_cast (show 6 ≤ n by omega)
  have hlog : Real.log 2 ≤ 0.7 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 5)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have h := Real.add_one_le_exp (-(Real.log 2/n))
  rw [Real.exp_neg,←one_div,le_div_iff₀ (by positivity)] at h
  change (-_+1)*μ ≤ 1 at h
  rw [le_div_iff₀ (by positivity)]
  field_simp at h
  nlinarith

theorem terminal_amplitude (hn : 3 ≤ n) :
    0.8/(n:ℝ)*((1+2/n)/(1-0.8/n))^n ≤ 4 := by
  by_cases hu : n ≤ 5
  · interval_cases n <;> norm_num
  have hn0 : 0 < n := by omega
  have hn' : 6 ≤ (n:ℝ) := by exact_mod_cast (show 6 ≤ n by omega)
  have hp : (0:ℝ) < 1-0.8/n := by field_simp; linarith
  have h : (1+2/(n:ℝ))/(1-0.8/n) ≤ Real.exp (3.25/n) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [div_le_iff₀ hp]
    field_simp
    linarith
  have hh := pow_le_pow_left₀ (by positivity) h n
  rw [←Real.exp_nat_mul,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] at hh
  have he : Real.exp 3.25 ≤ 28 := by
    have hh : Real.exp (3.25+0.75) ≤ 55 := by
      rw [show (3.25:ℝ)+0.75 = (4:ℕ)*1 by norm_num,Real.exp_nat_mul]
      exact (pow_le_pow_left₀ (by positivity) (show Real.exp 1 ≤ 2.72 by
        linarith [Real.exp_one_lt_d9]) 4).trans (by norm_num)
    rw [Real.exp_add] at hh
    linarith [mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg
      (by norm_num : (0:ℝ) ≤ 0.75)) (Real.exp_pos 3.25).le]
  exact (mul_le_mul_of_nonneg_left (hh.trans he) (by positivity : (0:ℝ) ≤ 0.8/n)).trans
    (by field_simp; linarith)

theorem terminal_knots (hn : 2 ≤ n) :
    ∃ u w : ℝ, 0 ≤ u ∧ u ≤ w ∧ 0.5+1/n ≤ |2*u-w| ∧
      ∀ x : ℝ, 0 ≤ x → 0 ≤ 2^(n-1)*profile 0 u w n x ∧ 2^(n-1)*profile 0 u w n x ≤ 2 := by
  rcases hn.eq_or_lt with h|h
  · subst n
    refine ⟨0,1,le_rfl,by norm_num,by norm_num,?_⟩
    intro x hx
    have h1 : hinge 0 x = 0 := max_eq_right (by linarith)
    have h2 : hinge 1 x ≤ 1 := max_le (by linarith) (by norm_num)
    have h3 : 0 ≤ hinge 1 x := le_max_right _ _
    norm_num [profile,h1]
    constructor <;> nlinarith [abs_of_nonneg h3]
  obtain ⟨μ,hm,he,hb⟩ := upper_root_two h
  let u := ((1+2/(n:ℝ))/(1-0.8/n))/2
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < n := by omega
  have hp : (0:ℝ) < 1-0.8/n := by field_simp; linarith
  have hu : 0 < u := by unfold u; positivity
  refine ⟨u,μ*u,hu.le,le_mul_of_one_le_left hu.le hm,?_,?_⟩
  · refine le_trans ?_ (le_abs_self _)
    have hh : (1-0.8/n)*u = 0.5+1/n := by
      unfold u
      rw [←mul_div_assoc,mul_div_cancel₀ _ hp.ne']
      ring
    linarith only [hh,mul_le_mul_of_nonneg_right hb hu.le]
  intro x hx
  obtain ⟨hl,hh⟩ := two_knot_half hn hu.le hm he hx
  refine ⟨by positivity, (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 2^(n-1))).trans ?_⟩
  rw [show 2^(n-1)*((μ-1)*((μ*u)^n/2)) = (μ-1)*(2*u)^n/2 by
    rw [mul_pow,he,mul_pow,show (2:ℝ)^n = 2^(n-1)*2 by rw [←pow_succ,Nat.sub_add_cancel hn0]]
    ring]
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (2*u)^n)) (by norm_num : (0:ℝ) ≤ 2))
  rw [show 2*u = (1+2/(n:ℝ))/(1-0.8/n) by unfold u; ring]
  linarith [terminal_amplitude h]

theorem terminal_test (hn : 2 ≤ n) :
    ∃ f : ℝ → ℝ, Admissible n f ∧ sigma n * (0.5+1/n) ≤
      |iteratedDeriv (n-1) f 0| := by
  obtain ⟨u,w,hu,hw,hk,hb⟩ := terminal_knots hn
  have hn0 : 0 < n := by omega
  let f := fun t => (-1+283/320) + candidate 0 u w n t
  have hj (t : ℝ) : iteratedDeriv (n-1) f t = iteratedDeriv (n-1) (candidate 0 u w n) t :=
    iteratedDeriv_const_add (by omega) _
  refine ⟨f,admissible_of_test ⟨contDiff_const.add (candidate_smooth _ _ _ _ hn0),?_,?_⟩,?_⟩
  · intro x hx
    unfold f candidate
    rw [abs_le]
    constructor <;> linarith [(hb x hx).1,(hb x hx).2]
  · intro x y
    rw [hj,hj]
    exact candidate_sharp hu hw _ hn0 _ _
  have hs : 0 < sigma n := by unfold sigma; positivity
  rw [hj,candidate_jet _ _ _ _ _ (by omega),jetAt,ite_eq_right (by omega : ¬ n-1 = 0),
    sub_zero,show n-(n-1)=1 by omega,Nat.factorial_one,Nat.cast_one,div_one,abs_mul,abs_mul,
    abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos hs]
  apply mul_le_mul_of_nonneg_left _ hs.le
  refine hk.trans_eq ?_
  rw [show profile 0 u w 1 0 = -(2*u-w) by simp [profile,hinge,hu,hu.trans hw]; ring,abs_neg]

#print axioms terminal_test
end KiwiLean.R411.Terminal
