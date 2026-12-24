import KiwiLean.R199.RealSpectrum
import KiwiLean.R199.GSProfile

/-!
# R199 §4: large positive means

This deduction needs two published analytic inputs: the real spectrum
with equality criterion (GS Corollary 1), and the approximation of a
real sign mean by its small-prime Euler factor times the real integral
profile. The latter is stated here with just the two profile inequalities
used in the argument (GS Theorem 5.1 and Proposition 3.6). These are
explicit hypotheses, not axioms.

The deduction avoids both the prime number theorem and an exponential
interpolation: a rational bound on the Euler factor and the Chebyshev
estimate of GSProfile are sufficient.
-/

namespace KiwiLean.R199

open Finset Filter GSProfile
noncomputable section

namespace GSProfile

def small (N : ℕ) (h : Sign) := (h.negPrimes N).filter fun p : ℕ => (p:ℝ) ≤ scale N
def big (N : ℕ) (h : Sign) := (h.negPrimes N).filter fun p : ℕ => scale N < (p:ℝ)
def euler (P : Finset ℕ) : ℝ := ∏ p ∈ P, ((p:ℝ)-1)/(p+1)

theorem mass_split (N : ℕ) (h : Sign) :
    mass (small N h) + mass (big N h) = mass (h.negPrimes N) := by
  simp only [mass,small,big,← not_le]
  exact sum_filter_add_sum_filter_not _ _ _

theorem euler_nonneg {P : Finset ℕ} (hP : ∀ p ∈ P, 2 ≤ p) : 0 ≤ euler P := by
  refine prod_nonneg fun p hp => ?_
  have h : (2:ℝ) ≤ p := by exact_mod_cast hP p hp
  exact div_nonneg (by linarith) (by positivity)

theorem euler_bound {P : Finset ℕ} (hP : ∀ p ∈ P, 2 ≤ p) :
    euler P * (1 + 2 * mass P) ≤ 1 := by
  induction P using Finset.induction_on with
  | empty => simp [mass,euler]
  | @insert p P hnot ih =>
    have hp : (2:ℝ) ≤ p := by exact_mod_cast hP p (mem_insert_self _ _)
    have hp0 : (0:ℝ) < p := by linarith
    have hQ (q : ℕ) (hq : q ∈ P) := hP q (mem_insert_of_mem hq)
    have he := euler_nonneg hQ
    have hm := mass_nonneg P
    have hfac : ((p:ℝ)-1)/(p+1) * (1 + 2*(p:ℝ)⁻¹) ≤ 1 := by
      field_simp
      linarith
    have hp' : 0 ≤ ((p:ℝ)-1)/(p+1) := div_nonneg (by linarith) (by positivity)
    rw [show euler (insert p P) = ((p:ℝ)-1)/(p+1) * euler P by
          simp only [euler,prod_insert hnot],
        show mass (insert p P) = (p:ℝ)⁻¹ + mass P by simp [mass,hnot]]
    calc
      _ ≤ ((p:ℝ)-1)/(p+1) * euler P * ((1+2*(p:ℝ)⁻¹) * (1+2*mass P)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp' he)
        nlinarith [mul_nonneg (inv_nonneg.mpr hp0.le) hm]
      _ = ((p:ℝ)-1)/(p+1) * (1+2*(p:ℝ)⁻¹) * (euler P * (1+2*mass P)) := by ring
      _ ≤ 1 * 1 := mul_le_mul hfac (ih hQ) (by positivity) zero_le_one
      _ = 1 := one_mul _

private theorem quadratic {a I : ℝ} (ha : 0 ≤ a) (hI : 0 ≤ I) (hI' : I ≤ 1)
    (h : 46/100 ≤ I + 7/10 * a) : 1-I+I^2/2 ≤ 13/20 * (1+a) := by
  rcases le_total I (46/100) with h₁|h₁
  · nlinarith [mul_nonneg hI (sub_nonneg.mpr h₁)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hI')]

theorem profile_bound {e a b I σ : ℝ} (he : 0 ≤ e) (ha : 0 ≤ a)
    (hI : 0 ≤ I) (hs : 7/5 * b ≤ I + 1/150) (h : 1/3 ≤ a+b)
    (he' : e*(1+2*a) ≤ 1) (h₁ : 1 ≤ I → σ ≤ hallD)
    (h₂ : I ≤ 1 → σ ≤ 1-I+I^2/2) : e*σ ≤ hallD := by
  rcases le_total 1 I with hI'|hI'
  · have eu : e ≤ 1 := by nlinarith [mul_nonneg he ha]
    exact (mul_le_mul_of_nonneg_left (h₁ hI') he).trans
      (mul_le_of_le_one_left (by linarith [hallD_gt]) eu)
  · have hq := quadratic (a := 2*a) (by positivity) hI hI' (by linarith)
    have hmul := mul_le_mul_of_nonneg_left ((h₂ hI').trans hq) he
    linarith [hallD_gt]

end GSProfile

/-- GS real-sign mean approximation (deduction of Corollary 1) with
the only two required bounds on the terminal value of the profile.
`score` is the first inclusion-exclusion integral in v=y^t coordinates. -/
def GSMeanApproximation : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ h : Sign, ∃ σ : ℝ,
    |h.mean N - euler (small N h) * σ| ≤ ε ∧
    (1 ≤ score N (big N h) → σ ≤ hallD) ∧
    (score N (big N h) ≤ 1 →
      σ ≤ 1-score N (big N h)+(score N (big N h))^2/2)

theorem GSMeanApproximation.largeRealMean (hgs : GSMeanApproximation) : LargeRealMean := by
  intro ε he
  filter_upwards [hgs (ε/2) (by positivity),score_lower] with N hN hscore h hh
  by_contra! hmass
  obtain ⟨σ,hσ,h₁,h₂⟩ := hN h
  have hs (p : ℕ) (hp : p ∈ small N h) :=
    Nat.two_le_of_mem_primesLE ((h.mem_negPrimes.mp (mem_filter.mp hp).1).1)
  have hb : big N h ⊆ Nat.primesLE N := fun _ hp =>
    (h.mem_negPrimes.mp (mem_filter.mp hp).1).1
  have hI := hscore _ hb (fun _ hp => (mem_filter.mp hp).2)
  rw [← mass_split N h] at hmass
  have hu := profile_bound (euler_nonneg hs) (mass_nonneg _) (score_nonneg hb)
    hI hmass (euler_bound hs) h₁ h₂
  linarith [(abs_le.mp hσ).2]

theorem realInput_of_GS (hgs : GSCorollary) (happrox : GSMeanApproximation) : RealInput :=
  hgs.realInput happrox.largeRealMean

end
end KiwiLean.R199
