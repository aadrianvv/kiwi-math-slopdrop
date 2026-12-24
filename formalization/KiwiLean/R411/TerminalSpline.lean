import KiwiLean.R411.IntervalDilation

/-! # A two-knot test for the last derivative orders

Choose the knots u and w so that wⁿ=2uⁿ. This cancels the value at zero,
while the difference of the penultimate derivatives retains a gain of
order 1/n over the single-knot test.
-/
namespace KiwiLean.R411.Terminal
open Set Real Spline

variable {n k : ℕ} {u μ x : ℝ}

theorem two_knot_bound (hn : 0 < n) (hu : 0 ≤ u) (hm : 1 ≤ μ) (he : μ^n = 2)
    (hx : 0 ≤ x) :
    0 ≤ profile 0 u (μ*u) n x ∧ profile 0 u (μ*u) n x ≤ (μ-1)*(μ*u)^n := by
  let a := hinge (μ*u) x
  let b := μ * hinge u x
  have hm' : 0 < μ := by linarith
  have ha : 0 ≤ a := le_max_right _ _
  have hb : 0 ≤ b := mul_nonneg hm'.le (le_max_right _ _)
  have he' : profile 0 u (μ*u) n x = a^n-b^n := by
    have hz : hinge 0 x = 0 := max_eq_right (by linarith)
    rw [profile,hz,zero_pow hn.ne',mul_zero]
    unfold b a
    rw [mul_pow,he]
    ring
  have hba : b ≤ a := by
    unfold b a hinge
    rw [mul_max_of_nonneg _ _ hm'.le,mul_zero]
    exact max_le_max (by nlinarith) le_rfl
  rw [he']
  refine ⟨sub_nonneg.mpr (pow_le_pow_left₀ hb hba _),?_⟩
  rcases le_total (μ*u) x with h|h
  · have h0 : a = 0 := max_eq_right (by linarith)
    rw [h0,zero_pow hn.ne']
    exact (sub_nonpos.mpr (by positivity)).trans (mul_nonneg (by linarith) (by positivity))
  have ha' : a = μ*u-x := max_eq_left (sub_nonneg.mpr h)
  have hh : a-b ≤ (μ-1)*x := by
    have := mul_le_mul_of_nonneg_left (le_max_left (u-x) (0:ℝ)) hm'.le
    unfold b hinge
    linarith
  have h1 := pow_add_mul_le_add_pow ha (show 0 ≤ 2*a+(b-a) by linarith) n
  have h2 := pow_add_mul_le_add_pow ha (show 0 ≤ 2*a+x by linarith) n
  rw [add_sub_cancel] at h1
  rw [show a+x = μ*u by linarith] at h2
  linarith only [h1,mul_le_mul_of_nonneg_left hh (show 0 ≤ (n:ℝ)*a^(n-1) by positivity),
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hm),
    mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ a^n by positivity)]

theorem two_knot_parameters_of_hundred (hn : 100 ≤ n) :
    ∃ u μ : ℝ, 0 < u ∧ 1 ≤ μ ∧ μ^n = 2 ∧
      2^(n-1) * ((μ-1)*(μ*u)^n) ≤ 1 ∧ 0.5+1.98/n ≤ 2*u-μ*u := by
  let μ := Real.exp (Real.log 2/n)
  let u := (1+4.8/(n:ℝ))/2
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < n := by omega
  have hp : 0 < u := by unfold u; positivity
  have hm : 1 ≤ μ := Real.one_le_exp_iff.mpr (div_nonneg (Real.log_nonneg (by norm_num)) (by positivity))
  have he : μ^n = 2 := by
    rw [show μ = _ from rfl,←Real.exp_nat_mul,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),
      Real.exp_log (by norm_num)]
  have hb := one_add_mul_le_pow (show -2 ≤ μ-1 by linarith) n
  rw [add_sub_cancel,he] at hb
  have hl : μ-1 ≤ 0.72/n := by
    have hlog : Real.log 2 ≤ 0.7 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 5)
      norm_num [Finset.sum_range_succ,Nat.factorial]
    have h := Real.add_one_le_exp (-(Real.log 2/n))
    rw [Real.exp_neg,←one_div,le_div_iff₀ (by positivity)] at h
    change (-_+1)*μ ≤ 1 at h
    have hμ : μ ≤ 1.01 := by nlinarith
    rw [le_div_iff₀ (by positivity)]
    field_simp at h
    nlinarith
  refine ⟨u,μ,hp,hm,he,?_,?_⟩
  · have hh : (2*u)^n ≤ Real.exp 4.8 := by
      have hh : 2*u ≤ Real.exp (4.8/n) := by unfold u; linarith [Real.add_one_le_exp (4.8/n)]
      refine (pow_le_pow_left₀ (by positivity) hh n).trans_eq ?_
      rw [←Real.exp_nat_mul,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    have he' : Real.exp 4.8 ≤ 130 := by
      have hh : Real.exp (4.8+0.2) ≤ 156 := by
        rw [show (4.8:ℝ)+0.2 = (5:ℕ)*1 by norm_num,Real.exp_nat_mul]
        exact (pow_le_pow_left₀ (by positivity) (show Real.exp 1 ≤ 2.72 by
          linarith [Real.exp_one_lt_d9]) 5).trans (by norm_num)
      rw [Real.exp_add] at hh
      linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp 0.2) (Real.exp_pos 4.8).le]
    rw [show 2^(n-1)*((μ-1)*(μ*u)^n) = (μ-1)*(2*u)^n by
      rw [mul_pow,he,mul_pow,show (2:ℝ)^n = 2^(n-1)*2 by rw [←pow_succ,Nat.sub_add_cancel hn0]]
      ring]
    exact (mul_le_mul hl (hh.trans he') (by positivity) (by positivity)).trans
      (by field_simp; linarith)
  have hw := mul_le_mul_of_nonneg_right hl hp.le
  unfold u at hw ⊢
  field_simp at hw ⊢
  nlinarith

theorem two_knot_of_hundred (hn : 100 ≤ n) :
    ∃ f : ℝ → ℝ, Admissible n f ∧ sigma n * (0.5+1.98/n) ≤
      |iteratedDeriv (n-1) f 0| := by
  obtain ⟨u,μ,hu,hm,he,hb,hk⟩ := two_knot_parameters_of_hundred hn
  have hn0 : 0 < n := by omega
  have hμ : 0 < μ := by linarith
  have hu' := le_mul_of_one_le_left hu.le hm
  refine ⟨candidate 0 u (μ*u) n,admissible_of_test ⟨candidate_smooth _ _ _ _ hn0,?_,
    candidate_sharp hu.le hu' _ hn0⟩,?_⟩
  · intro x hx
    obtain ⟨hl,hh⟩ := two_knot_bound hn0 hu.le hm he hx
    unfold candidate
    rw [abs_le]
    constructor <;> linarith [mul_nonneg (show (0:ℝ) ≤ 2^(n-1) by positivity) hl,
      mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ 2^(n-1) by positivity)]
  have hs : 0 < sigma n := by unfold sigma; positivity
  rw [candidate_jet _ _ _ _ _ (by omega),jetAt,ite_eq_right (by omega : ¬ n-1 = 0),
    sub_zero,show n-(n-1)=1 by omega,Nat.factorial_one,Nat.cast_one,div_one,abs_mul,abs_mul,
    abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos hs]
  apply mul_le_mul_of_nonneg_left _ hs.le
  refine hk.trans ((le_of_eq ?_).trans (neg_le_abs _))
  simp [profile,hinge,hu.le,(mul_pos hμ hu).le]
  ring

theorem two_knot_parameters (hn : 256 ≤ n) :
    ∃ u μ : ℝ, 0 < u ∧ 1 ≤ μ ∧ μ^n = 2 ∧
      2^(n-1) * ((μ-1)*(μ*u)^n) ≤ 1 ∧ 0.5+1.98/n ≤ 2*u-μ*u :=
  two_knot_parameters_of_hundred (by omega)

theorem two_knot (hn : 256 ≤ n) :
    ∃ f : ℝ → ℝ, Admissible n f ∧ sigma n * (0.5+1.98/n) ≤
      |iteratedDeriv (n-1) f 0| :=
  two_knot_of_hundred (by omega)

#print axioms two_knot_of_hundred
end KiwiLean.R411.Terminal
