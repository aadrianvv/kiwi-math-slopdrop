import KiwiLean.R199.SignToggle

/-!
# R199: removing all small negative primes

The Euler-factor approximation here is entirely elementary for
signs of bounded negative-prime mass. The explicit estimate is
uniform in the choice of sign, the cutoff and the subset toggled.
-/

namespace KiwiLean.R199.Sign

open Finset Real GSProfile
noncomputable section

variable (h : Sign)

theorem euler_approx {X C : ℝ} (hx : 1 ≤ X) (hc : mass (h.negPrimes ⌊X⌋₊) ≤ C)
    {P : Finset ℕ} (sub : P ⊆ h.negPrimes ⌊X⌋₊) :
    |h.avg X - euler P * (h.toggle P).avg X| * log X ≤
      2*exp (4*C)*(∑ p ∈ P, (68+4*log p)/p) := by
  induction P using Finset.induction_on with
  | empty => simp [euler]
  | @insert p P out ih =>
    obtain ⟨hp,hP⟩ := insert_subset_iff.mp sub
    have pr (q : ℕ) (hq : q ∈ P) := Nat.two_le_of_mem_primesLE
      (h.mem_negPrimes.mp (hP hq)).1
    have en := euler_nonneg pr
    have eu : euler P ≤ 1 := by
      nlinarith [euler_bound pr,mul_nonneg en (mass_nonneg P)]
    have he : euler (insert p P) * (h.toggle (insert p P)).avg X =
        euler P * (((p:ℝ)-1)/(p+1)*(h.toggle (insert p P)).avg X) := by
      rw [euler,prod_insert out,euler]
      ring
    rw [he,sum_insert out,mul_add]
    have ab := abs_sub_le (h.avg X) (euler P * (h.toggle P).avg X)
      (euler P * (((p:ℝ)-1)/(p+1)*(h.toggle (insert p P)).avg X))
    rw [← mul_sub,abs_mul,abs_of_nonneg en] at ab
    apply (mul_le_mul_of_nonneg_right ab (log_nonneg hx)).trans
    rw [add_mul,mul_assoc (euler P),add_comm]
    exact add_le_add ((mul_le_of_le_one_left
      (mul_nonneg (abs_nonneg _) (log_nonneg hx)) eu).trans (h.euler_step hc hP hp out)) (ih hP)

theorem suppress {X Y C : ℝ} (hx : 1 ≤ X) (hy : 1 ≤ Y)
    (hc : mass (h.negPrimes ⌊X⌋₊) ≤ C)
    {P : Finset ℕ} (sub : P ⊆ h.negPrimes ⌊X⌋₊) (hs : ∀ p ∈ P, (p:ℝ) ≤ Y) :
    |h.avg X - euler P * (h.toggle P).avg X| * log X ≤
      2*exp (4*C)*(68*C+4*(log Y+4)) := by
  have sp : P ⊆ Nat.primesLE ⌊Y⌋₊ := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (hs p hp),
      Nat.prime_of_mem_primesLE (h.mem_negPrimes.mp (sub hp)).1⟩
  have logsum : ∑ p ∈ P, log p / (p:ℝ) ≤ log Y + 4 := by
    apply le_trans _ (show Mertens.weighted Y ≤ log Y + 4 by
      linarith [(abs_le.mp (Mertens.weighted_bound hy)).2])
    apply sum_le_sum_of_subset_of_nonneg sp
    intro p hp _
    exact div_nonneg (log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le))
      (by positivity)
  have he : ∑ p ∈ P, (68+4*log p)/p = 68*mass P + 4*(∑ p ∈ P, log p/(p:ℝ)) := by
    rw [mass,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    ring
  apply (h.euler_approx hx hc sub).trans
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [(mass_mono sub).trans hc]

end
end KiwiLean.R199.Sign
