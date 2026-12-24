import KiwiLean.R411.TerminalTest
import KiwiLean.R411.FourKnotWitness

/-! # Cubic jet witnesses for 4 ≤ n ≤ 16 -/
namespace KiwiLean.R411.Third
open Set Spline
variable {n : ℕ}

theorem first_knots (hn : 4 ≤ n) (hu : n ≤ 6) :
    ∃ u v : ℝ, 0 < u ∧ 1 ≤ v ∧ 2 ≤ v^n ∧ (v-1)*(2*u)^n ≤ 4 ∧
      0.064 ≤ (2-v^3)*u^3/6 := by
  interval_cases n
  · exact ⟨1.07,1.19,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨0.95,1.15,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  exact ⟨0.89,1.123,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem first_test (hn : 4 ≤ n) (hu : n ≤ 6) :
    ∃ f : ℝ → ℝ, Admissible n f ∧ 0.064*sigma n ≤ |iteratedDeriv (n-3) f 0| := by
  obtain ⟨u,v,hp,hv,hv',hamp,ht⟩ := first_knots hn hu
  obtain ⟨μ,hm,he,_⟩ := Terminal.upper_root_two (by omega : 3 ≤ n)
  have hm' : μ ≤ v := le_of_pow_le_pow_left₀ (by omega : n ≠ 0) (by linarith) (he.le.trans hv')
  let w := μ*u
  have hn0 : 0 < n := by omega
  have hμ : 0 < μ := by linarith
  have hw : u ≤ w := le_mul_of_one_le_left hp.le hm
  let f := fun t => (-1+283/320) + candidate 0 u w n t
  have hj (k : ℕ) (hk : 0 < k) (t : ℝ) :
      iteratedDeriv k f t = iteratedDeriv k (candidate 0 u w n) t :=
    iteratedDeriv_const_add hk _
  refine ⟨f,admissible_of_test ⟨contDiff_const.add (candidate_smooth _ _ _ _ hn0),?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨hl,hh⟩ := Terminal.two_knot_half (by omega : 2 ≤ n) hp.le hm he hx
    have h1 := mul_nonneg (by positivity : 0 ≤ (2:ℝ)^(n-1)) hl
    have h2 := mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 2^(n-1))
    change 2^(n-1)*profile 0 u w n x ≤ 2^(n-1)*((μ-1)*((μ*u)^n/2)) at h2
    rw [show 2^(n-1)*((μ-1)*((μ*u)^n/2)) = (μ-1)*(2*u)^n/2 by
      rw [mul_pow,he,mul_pow,show (2:ℝ)^n = 2^(n-1)*2 by rw [←pow_succ,Nat.sub_add_cancel hn0]]
      ring] at h2
    unfold f candidate
    rw [abs_le]
    constructor <;> linarith only [h1,h2,hamp,
      mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ (2*u)^n)]
  · intro x y
    rw [hj _ (by omega),hj _ (by omega)]
    exact candidate_sharp hp.le hw _ hn0 _ _
  have hs : 0 < sigma n := by unfold sigma; positivity
  rw [mul_comm (0.064:ℝ),hj _ (by omega),candidate_jet _ _ _ _ _ (by omega),jetAt,
    ite_eq_right (by omega : ¬ n-3 = 0),sub_zero,show n-(n-3)=3 by omega,
    abs_mul,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos hs,
    show |(Nat.factorial 3:ℝ)| = 6 by norm_num [Nat.factorial],div_mul_eq_mul_div,
    mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hs.le
  refine ht.trans (div_le_div_of_nonneg_right ?_ (by norm_num))
  refine le_trans ?_ (neg_le_abs _)
  have he' : profile 0 u w 3 0 = -2*u^3+(μ*u)^3 := by
    simp [profile,hinge,hp.le,hp.le.trans hw,w]
  rw [he',mul_pow]
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hμ.le hm' 3)
    (by positivity : 0 ≤ u^3)]

theorem four_jet (s : Fin 10) :
    0.064*sigma (Four.order s) ≤ |iteratedDeriv (Four.order s-3) (Four.test s) 0| := by
  have hc : ∀ i : Fin 10, let z := Four.knots i
      384*10^24 ≤ 2*z.a^3-2*z.b^3+2*z.c^3-z.d^3 := by decide +kernel
  obtain ⟨ha,hab,hbc,hcd⟩ := Four.knot_order s
  have hs : 7 ≤ Four.order s := by unfold Four.order; omega
  have hp : 0 < sigma (Four.order s) := by unfold sigma; positivity
  simp only [Four.test,Four.shifted_jet _ _ _ _ _ _ (by omega : Four.order s-3 < Four.order s)
    (by omega),show Four.order s-(Four.order s-3)=3 by omega,
    abs_mul,abs_div,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos hp,
    show |(Nat.factorial 3:ℝ)| = 6 by norm_num [Nat.factorial]]
  rw [mul_comm (0.064:ℝ),div_mul_eq_mul_div,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hp.le
  rw [le_div_iff₀ (by norm_num)]
  refine le_trans ?_ (le_abs_self _)
  simp only [Four.wave,hinge,sub_zero,max_eq_left ha,max_eq_left (ha.trans hab),
    max_eq_left ((ha.trans hab).trans hbc),max_eq_left (((ha.trans hab).trans hbc).trans hcd)]
  have he := Int.cast_le (R := ℝ) |>.mpr (hc s)
  unfold Four.knot
  push_cast at he
  linarith only [he]

theorem small_test (hn : 4 ≤ n) (hu : n ≤ 16) :
    ∃ f : ℝ → ℝ, Admissible n f ∧ 0.064*sigma n ≤ |iteratedDeriv (n-3) f 0| := by
  by_cases h : n ≤ 6
  · exact first_test hn h
  let s : Fin 10 := ⟨n-7,by omega⟩
  rw [show n = Four.order s by unfold Four.order; dsimp [s]; omega]
  exact ⟨Four.test s,admissible_of_test (Four.test_admissible s),four_jet s⟩

#print axioms small_test
end KiwiLean.R411.Third
