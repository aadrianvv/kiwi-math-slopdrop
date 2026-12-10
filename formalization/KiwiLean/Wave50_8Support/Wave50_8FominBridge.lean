module

public import KiwiLean.Wave50_8Support.Wave50_8Stirling
public import KiwiLean.Wave50_8Support.Wave50_8UpperBridge
public import KiwiLean.Wave50_8Support.Wave50_8Moebius

@[expose] public section

open scoped BigOperators
open Real ArithmeticFunction
namespace KiwiLean.Wave50_8

theorem cubic_degree_bound (n f : ℝ) (hn : 15 ≤ n)
    (hf : n*(n-1)*(n-5)/6 ≤ f) : n^3/12 ≤ f := by
  apply le_trans _ hf
  have H : 0 ≤ n*(n*(n-12)) := mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  have J : 0 ≤ n := by linarith
  nlinarith

theorem cycleSign_abs (n d : ℕ) : |cycleSign n d| = 1 := by
  unfold cycleSign
  split_ifs <;> norm_num

theorem normalized_fomin_term (n d : ℕ) (hn : 0 < n) (hd : 1 < d) (hdvd : d ∣ n)
    (f χ : ℝ) (hf : 0 < f)
    (hχ : |χ| ≤ ((((n/d).factorial:ℝ)*(d:ℝ)^(n/d)) /
      ((n.factorial:ℝ)^(1/(d:ℝ)))) * f^(1/(d:ℝ))) :
    |χ/f| ≤ exp 1*(n:ℝ)^(1/2:ℝ)*(n:ℝ)^(-1/(2*(d:ℝ)))*f^(-(1-1/(d:ℝ))) := by
  have hdiv : 0 < n/d := by
    have H := Nat.div_mul_cancel hdvd
    exact Nat.pos_of_ne_zero (fun hh => hn.ne' (by simpa [hh] using H.symm))
  have HH := factorial_ratio_uniform (n/d) d hdiv (by omega)
  rw [Nat.div_mul_cancel hdvd] at HH
  have HE : f^(1/(d:ℝ))/f = f^(-(1-1/(d:ℝ))) := by
    rw [show -(1-1/(d:ℝ)) = 1/(d:ℝ)-1 by ring,rpow_sub hf,rpow_one]
  rw [abs_div,abs_of_pos hf]
  calc
    _ ≤ _ := div_le_div_of_nonneg_right hχ hf.le
    _ = ((((n/d).factorial:ℝ)*(d:ℝ)^(n/d)) / ((n.factorial:ℝ)^(1/(d:ℝ)))) *
        f^(-(1-1/(d:ℝ))) := by rw [mul_div_assoc,HE]
    _ ≤ _ := mul_le_mul_of_nonneg_right HH (by positivity)

/-- Discharge the off-list interface directly from the actual shape
degree and individual Fomin–Lulov character bound. w is the Möbius
coefficient, possibly multiplied by the transpose sign. -/
theorem rowEstimate_other_of_fomin (n : ℕ) (hn : 15 ≤ n) (f : ℝ)
    (hDegree : (n:ℝ)*((n:ℝ)-1)*((n:ℝ)-5)/6 ≤ f)
    (χ w : ℕ → ℝ)
    (hWeight : ∀ d ∈ n.divisors, |w d| ≤ 1)
    (hχ : ∀ d ∈ n.divisors, 1 < d →
      |χ d| ≤ ((((n/d).factorial:ℝ)*(d:ℝ)^(n/d)) /
        ((n.factorial:ℝ)^(1/(d:ℝ)))) * f^(1/(d:ℝ))) :
    RowEstimate n (exp 1) (∑ d ∈ n.divisors.filter (fun d => 1 < d), w d*(χ d/f)) := by
  have hnR : (15:ℝ) ≤ n := by exact_mod_cast hn
  have hF := cubic_degree_bound n f hnR hDegree
  have hf : 0 < f := lt_of_lt_of_le (by positivity) hF
  apply RowEstimate.other f (fun d => w d*(χ d/f)) hF _ rfl
  intro d hd hd1
  rw [abs_mul]
  calc
    _ ≤ 1*|χ d/f| := mul_le_mul_of_nonneg_right (hWeight d hd) (abs_nonneg _)
    _ ≤ _ := by
      rw [one_mul]
      exact normalized_fomin_term n d (by omega) hd1 (Nat.dvd_of_mem_divisors hd)
        f (χ d) hf (hχ d hd hd1)

#print axioms rowEstimate_other_of_fomin
end KiwiLean.Wave50_8
