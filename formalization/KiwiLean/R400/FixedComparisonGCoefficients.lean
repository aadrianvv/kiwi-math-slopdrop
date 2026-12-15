import KiwiLean.R400.FixedComparisonGAnalytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Sign of the genuine comparison-G Taylor coefficients in §5

The recurrence uses raw derivatives, not factorial-normalized
coefficients. If Dₘ=−G⁽²ᵐ⁺²⁾(0) and Tₙ=tan⁽ⁿ⁾(0), then
Dₘ₊₁=2T₂ₘ₊₁−4Dₘ and the source induction is exactly
0 < 4Dₘ < 2T₂ₘ₊₁. Factorials are needed only when evaluating the
Taylor series.
-/

namespace KiwiLean.R400.FixedComparisonGCoefficients

open Set Filter Metric Complex
open scoped Topology BigOperators
open FixedUnivalentResidues FixedComparisonGAnalytic
noncomputable section

private theorem zero_in_disk : (0:ℂ) ∈ ball (0:ℂ) (Real.pi/2) :=
  mem_ball_self (by positivity [Real.pi_pos])

private theorem tan_smooth_zero (n : ℕ) : ContDiffAt ℂ n Complex.tan (0:ℂ) := by
  have d : DifferentiableOn ℂ Complex.tan (ball (0:ℂ) (Real.pi/2)) := by
    intro z hz
    exact (Complex.hasDerivAt_tan (cos_ne_zero_of_inside
      (by simpa only [mem_ball, dist_zero_right] using hz))).differentiableAt.differentiableWithinAt
  exact ((d.analyticOnNhd isOpen_ball) 0 zero_in_disk).contDiffAt

private theorem tan_ode_eventual : deriv Complex.tan =ᶠ[𝓝 (0:ℂ)]
    (fun z => 1+Complex.tan z*Complex.tan z) := by
  filter_upwards [isOpen_ball.mem_nhds zero_in_disk] with z hz
  have nz := cos_ne_zero_of_inside (by simpa only [mem_ball, dist_zero_right] using hz)
  rw [Complex.deriv_tan, Complex.tan]
  field_simp [nz]
  linear_combination -(Complex.sin_sq_add_cos_sq z)

private theorem tan_derivative_recurrence {n : ℕ} (np : 0 < n) :
    iteratedDeriv (n+1) Complex.tan 0 =
      ∑ i ∈ Finset.range (n+1), (n.choose i : ℂ) *
        iteratedDeriv i Complex.tan 0 * iteratedDeriv (n-i) Complex.tan 0 := by
  rw [iteratedDeriv_succ', tan_ode_eventual.iteratedDeriv_eq n, iteratedDeriv_const_add np,
    iteratedDeriv_fun_mul (tan_smooth_zero n) (tan_smooth_zero n)]

def tanRaw (n : ℕ) : ℝ := (iteratedDeriv n Complex.tan (0:ℂ)).re

theorem tanRaw_zero : tanRaw 0 = 0 := by simp [tanRaw, iteratedDeriv_zero]

theorem tanRaw_one : tanRaw 1 = 1 := by
  rw [tanRaw, iteratedDeriv_one, Complex.deriv_tan]
  norm_num

private theorem tanReal_of_all {n : ℕ} (np : 0 < n)
    (known : ∀ i ≤ n, iteratedDeriv i Complex.tan 0 = (tanRaw i : ℂ)) :
    iteratedDeriv (n+1) Complex.tan 0 =
      ((∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*tanRaw i*tanRaw (n-i) : ℝ) : ℂ) := by
  rw [tan_derivative_recurrence np]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  rw [known i (by have := Finset.mem_range.mp hi; omega), known (n-i) (by omega)]

/-- The normalized or unnormalized tangent coefficients are real
nonnegative. This proof uses the genuine tan′=1+tan² identity. -/
theorem tanRaw_nonnegative_real (n : ℕ) :
    0 ≤ tanRaw n ∧ iteratedDeriv n Complex.tan 0 = (tanRaw n : ℂ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [tanRaw, iteratedDeriv_zero]
    | succ n =>
      by_cases zero : n = 0
      · subst n
        rw [tanRaw_one, iteratedDeriv_one, Complex.deriv_tan]
        norm_num
      · have np : 0 < n := Nat.pos_of_ne_zero zero
        have eq := tanReal_of_all np (fun i hi => (ih i (by omega)).2)
        have realEq : tanRaw (n+1) = ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*tanRaw i*tanRaw (n-i) :=
          by simpa only [tanRaw, Complex.ofReal_re] using congrArg Complex.re eq
        constructor
        · rw [realEq]
          apply Finset.sum_nonneg
          intro i hi
          have bi := Finset.mem_range.mp hi
          exact mul_nonneg (mul_nonneg (by positivity) (ih i bi).1) (ih (n-i) (by omega)).1
        · rw [realEq]
          exact eq

theorem tanRaw_recurrence {n : ℕ} (np : 0 < n) :
    tanRaw (n+1) = ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*tanRaw i*tanRaw (n-i) := by
  have eq := tanReal_of_all np (fun i _ => (tanRaw_nonnegative_real i).2)
  simpa only [tanRaw, Complex.ofReal_re] using congrArg Complex.re eq

theorem tanRaw_three : tanRaw 3 = 2 := by
  rw [tanRaw_recurrence (n := 2) (by omega)]
  norm_num [Finset.sum_range_succ, tanRaw_zero, tanRaw_one, Nat.choose_one_right]

/-- The two distinct positive Leibniz terms indexed by 1 and n−1
force the growth needed to propagate the sign of G's coefficients. -/
theorem tanRaw_growth {n : ℕ} (hn : 4 ≤ n) :
    4*tanRaw (n-1) ≤ tanRaw (n+1) := by
  let q (i : ℕ) : ℝ := (n.choose i : ℝ)*tanRaw i*tanRaw (n-i)
  have sub : ({1,n-1}:Finset ℕ) ⊆ Finset.range (n+1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hi ⊢
    omega
  have lower := Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun i _ _ => show 0 ≤ q i from mul_nonneg
      (mul_nonneg (by positivity) (tanRaw_nonnegative_real i).1) (tanRaw_nonnegative_real (n-i)).1)
  rw [Finset.sum_pair (by omega : (1:ℕ) ≠ n-1)] at lower
  have symmetric : n.choose (n-1) = n := by rw [Nat.choose_symm (by omega), Nat.choose_one_right]
  simp only [q, Nat.choose_one_right, symmetric, show n-(n-1)=1 by omega, tanRaw_one,
    mul_one] at lower
  rw [tanRaw_recurrence (by omega)]
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [(tanRaw_nonnegative_real (n-1)).1,
    mul_nonneg (show 0 ≤ (n:ℝ)-2 by linarith) (tanRaw_nonnegative_real (n-1)).1]

private theorem g_eventual_first : deriv comparisonG =ᶠ[𝓝 (0:ℂ)] gPrime := by
  filter_upwards [isOpen_ball.mem_nhds zero_in_disk] with z hz
  exact (comparisonG_hasDerivAt (by simpa only [mem_ball, dist_zero_right] using hz)).deriv

private theorem g_eventual_second : deriv gPrime =ᶠ[𝓝 (0:ℂ)] gSecond := by
  filter_upwards [isOpen_ball.mem_nhds zero_in_disk] with z hz
  exact (gPrime_hasDerivAt (by simpa only [mem_ball, dist_zero_right] using hz)).deriv

private theorem g_eventual_third : deriv gSecond =ᶠ[𝓝 (0:ℂ)]
    (fun z => -4*gPrime z-2*Complex.tan z) := by
  filter_upwards [isOpen_ball.mem_nhds zero_in_disk] with z hz
  exact (gSecond_hasDerivAt (by simpa only [mem_ball, dist_zero_right] using hz)).deriv

private theorem gPrime_smooth_zero (n : ℕ) : ContDiffAt ℂ n gPrime (0:ℂ) := by
  have d : DifferentiableOn ℂ gPrime (ball (0:ℂ) (Real.pi/2)) := by
    intro z hz
    exact (gPrime_hasDerivAt (by simpa only [mem_ball, dist_zero_right] using hz)).differentiableAt.differentiableWithinAt
  exact ((d.analyticOnNhd isOpen_ball) 0 zero_in_disk).contDiffAt

theorem comparisonG_raw_ode (n : ℕ) :
    iteratedDeriv (n+3) comparisonG 0 =
      -4*iteratedDeriv (n+1) comparisonG 0 - 2*iteratedDeriv n Complex.tan 0 := by
  have eFirst : iteratedDeriv (n+1) comparisonG 0 = iteratedDeriv n gPrime 0 := by
    rw [iteratedDeriv_succ', g_eventual_first.iteratedDeriv_eq n]
  have eDer :
      iteratedDeriv (n+3) comparisonG 0 =
        iteratedDeriv n (fun z => -4*gPrime z-2*Complex.tan z) 0 := by
    calc
      _ = iteratedDeriv (n+2) (deriv comparisonG) 0 := by rw [iteratedDeriv_succ']
      _ = iteratedDeriv (n+2) gPrime 0 := g_eventual_first.iteratedDeriv_eq _
      _ = iteratedDeriv (n+1) (deriv gPrime) 0 := by rw [iteratedDeriv_succ']
      _ = iteratedDeriv (n+1) gSecond 0 := g_eventual_second.iteratedDeriv_eq _
      _ = iteratedDeriv n (deriv gSecond) 0 := by rw [iteratedDeriv_succ']
      _ = _ := g_eventual_third.iteratedDeriv_eq _
  have cg : ContDiffAt ℂ n (fun z => (-4:ℂ)*gPrime z) (0:ℂ) :=
    contDiffAt_const.mul (gPrime_smooth_zero n)
  have ct : ContDiffAt ℂ n (fun z => (2:ℂ)*Complex.tan z) (0:ℂ) :=
    contDiffAt_const.mul (tan_smooth_zero n)
  rw [eDer, eFirst, iteratedDeriv_fun_sub cg ct, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field]

def negativeEvenDerivative (m : ℕ) : ℂ := -iteratedDeriv (2*m+2) comparisonG 0

def negativeEvenReal (m : ℕ) : ℝ := (negativeEvenDerivative m).re

theorem negativeEvenDerivative_recurrence (m : ℕ) :
    negativeEvenDerivative (m+1) =
      2*iteratedDeriv (2*m+1) Complex.tan 0 - 4*negativeEvenDerivative m := by
  have recurrence := comparisonG_raw_ode (2*m+1)
  rw [show 2*m+1+3=2*(m+1)+2 by omega, show 2*m+1+1=2*m+2 by omega] at recurrence
  unfold negativeEvenDerivative
  linear_combination -recurrence

private theorem negativeEvenDerivative_zero :
    negativeEvenDerivative 0 = ((2*Real.log 2-1 : ℝ):ℂ) := by
  have base : iteratedDeriv 2 comparisonG 0 = gSecond 0 := by
    rw [show (2:ℕ) = 1+1 by omega, iteratedDeriv_succ', g_eventual_first.iteratedDeriv_eq 1,
      iteratedDeriv_one, ← (gPrime_hasDerivAt (by simp [Real.pi_pos])).deriv]
  have l2 : Complex.log (2:ℂ) = (Real.log 2:ℂ) :=
    (Complex.ofReal_log (by norm_num : (0:ℝ) ≤ 2)).symm
  have eval : gSecond 0 = -2*Complex.log 2+1 := by simp [gSecond]
  rw [negativeEvenDerivative, show 2*0+2=2 by omega, base, eval, l2]
  push_cast
  ring

private theorem negativeEvenReal_zero : negativeEvenReal 0 = 2*Real.log 2-1 := by
  rw [negativeEvenReal, negativeEvenDerivative_zero, Complex.ofReal_re]

/-- The source's inequality 0<8maₘ<2tₘ, in raw derivatives.
Both the base m=1 of the manuscript and its small first step
are included exactly. -/
theorem negativeEven_invariant (m : ℕ) :
    negativeEvenDerivative m = (negativeEvenReal m:ℂ) ∧
      0 < negativeEvenReal m ∧ 4*negativeEvenReal m < 2*tanRaw (2*m+1) := by
  induction m with
  | zero =>
    refine ⟨by rw [negativeEvenDerivative_zero, negativeEvenReal_zero], ?_, ?_⟩
    · rw [negativeEvenReal_zero]
      linarith [Real.log_two_gt_d9]
    · rw [negativeEvenReal_zero, show 2*0+1=1 by omega, tanRaw_one]
      linarith [Real.log_two_lt_d9]
  | succ m ih =>
    have complexStep : negativeEvenDerivative (m+1) =
        ((2*tanRaw (2*m+1)-4*negativeEvenReal m : ℝ):ℂ) := by
      rw [negativeEvenDerivative_recurrence, (tanRaw_nonnegative_real _).2, ih.1]
      push_cast
      rfl
    have realStep : negativeEvenReal (m+1) = 2*tanRaw (2*m+1)-4*negativeEvenReal m := by
      rw [negativeEvenReal, complexStep, Complex.ofReal_re]
    refine ⟨by rw [complexStep, realStep], ?_, ?_⟩
    · rw [realStep]
      linarith [ih.2.2]
    · rw [realStep]
      by_cases mz : m=0
      · subst m
        rw [show 2*0+1=1 by omega, show 2*(0+1)+1=3 by omega,
          tanRaw_one, tanRaw_three, negativeEvenReal_zero]
        linarith [Real.log_two_gt_d9]
      · have growth := tanRaw_growth (show 4 ≤ 2*m+2 by omega)
        rw [show 2*m+2-1=2*m+1 by omega, show 2*m+2+1=2*(m+1)+1 by omega] at growth
        linarith [ih.2.1]

private theorem comparisonG_odd_deriv_zero {n : ℕ} (hn : Odd n) :
    iteratedDeriv n comparisonG 0 = 0 := by
  have e := iteratedDeriv_comp_neg n comparisonG (0:ℂ)
  rw [show (fun z => comparisonG (-z)) = comparisonG by funext z; exact comparisonG_even z,
    neg_zero, hn.neg_pow, one_pow, neg_one_smul] at e
  linear_combination (1/2:ℂ)*e

/-- All strictly positive Taylor degrees have real nonpositive
coefficients: odd degrees vanish, positive even degrees are negative. -/
theorem comparisonG_derivative_nonpositive_real {n : ℕ} (np : 0 < n) :
    ∃ c : ℝ, c ≤ 0 ∧ iteratedDeriv n comparisonG 0 = (c:ℂ) := by
  rcases Nat.even_or_odd n with even | odd
  · obtain ⟨m, mEq⟩ := even
    have existsK : ∃ k : ℕ, n=2*k+2 := ⟨m-1, by omega⟩
    obtain ⟨k, rfl⟩ := existsK
    obtain ⟨eq, pos, _⟩ := negativeEven_invariant k
    refine ⟨-negativeEvenReal k, (neg_nonpos.mpr pos.le), ?_⟩
    rw [negativeEvenDerivative] at eq
    rw [Complex.ofReal_neg]
    linear_combination -eq
  · exact ⟨0, le_rfl, by rw [comparisonG_odd_deriv_zero odd, Complex.ofReal_zero]⟩

end
end KiwiLean.R400.FixedComparisonGCoefficients
