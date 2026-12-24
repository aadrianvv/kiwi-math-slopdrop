import KiwiLean.R411.TerminalSpline

/-! # Quadratic jet of the two-knot endpoint test -/
namespace KiwiLean.R411.Terminal
open Set Real Spline

variable {n : ℕ} {u μ : ℝ}

theorem two_knot_quadratic_of_hundred (hn : 100 ≤ n) (hm : 1 ≤ μ) (he : μ^n = 2)
    (hk : 0.5+1.98/n ≤ 2*u-μ*u) : 0.125+0.95/n ≤ (2*u^2-(μ*u)^2)/2 := by
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < n := by omega
  have hb := one_add_mul_le_pow (show -2 ≤ μ-1 by linarith) n
  rw [add_sub_cancel,he] at hb
  have hl : μ-1 ≤ 1/n := by rw [le_div_iff₀ (by positivity)]; linarith
  have hh : μ-1 ≤ 0.01 := hl.trans (by field_simp; linarith)
  have he' : (1-0.03/n)*(2-μ)^2 ≤ 2-μ^2 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (show (n:ℝ)*(μ-1) ≤ 1 by linarith)
      (show 0 ≤ μ-1 by linarith),hh,sq_nonneg (μ-1)]
  have hs : (0.25:ℝ)+1.98/n ≤ (2*u-μ*u)^2 := by
    nlinarith [sq_nonneg (2*u-μ*u-0.5)]
  have h1 : (0.125:ℝ)+0.95/n ≤ (1-0.03/n)*(0.25+1.98/n)/2 := by
    field_simp
    linarith
  have h2 := mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ 1-0.03/n by field_simp; linarith)
  linarith only [h1,h2,mul_le_mul_of_nonneg_right he' (sq_nonneg u)]

theorem second_witness_of_hundred (hn : 100 ≤ n) :
    ∃ f : ℝ → ℝ, Admissible n f ∧ sigma n * (0.125+0.95/n) ≤
      |iteratedDeriv (n-2) f 0| := by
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
  rw [candidate_jet _ _ _ _ _ (by omega),jetAt,ite_eq_right (by omega : ¬ n-2 = 0),
    sub_zero,show n-(n-2)=2 by omega,abs_mul,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_pos hs]
  norm_num [Nat.factorial]
  have h := two_knot_quadratic_of_hundred hn hm he hk
  have hh : 2*u^2-(μ*u)^2 ≤ |profile 0 u (μ*u) 2 0| := by
    refine le_trans (le_of_eq ?_) (neg_le_abs _)
    simp [profile,hinge,hu.le,(mul_pos hμ hu).le]
    ring
  linarith only [mul_le_mul_of_nonneg_left h hs.le,mul_le_mul_of_nonneg_left hh hs.le]

theorem two_knot_quadratic (hn : 256 ≤ n) (hm : 1 ≤ μ) (he : μ^n = 2)
    (hk : 0.5+1.98/n ≤ 2*u-μ*u) : 0.125+0.95/n ≤ (2*u^2-(μ*u)^2)/2 :=
  two_knot_quadratic_of_hundred (by omega) hm he hk

theorem second_witness (hn : 256 ≤ n) :
    ∃ f : ℝ → ℝ, Admissible n f ∧ sigma n * (0.125+0.95/n) ≤
      |iteratedDeriv (n-2) f 0| :=
  second_witness_of_hundred (by omega)

#print axioms second_witness_of_hundred
end KiwiLean.R411.Terminal
