import PrimeNumberTheoremAnd.IEANTN.Mertens
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Quantitative reciprocal-prime estimates for the moving intervals in P11a. -/

namespace KiwiLean.P11a

open Finset

/-- Primes in a half-open interval with real endpoints. -/
noncomputable def intervalPrimes (a b : ℝ) : Finset ℕ :=
  (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime

/-- The sum of reciprocal primes in a half-open interval. -/
noncomputable def primeMass (a b : ℝ) : ℝ :=
  ∑ p ∈ intervalPrimes a b, (1 : ℝ) / p

theorem mem_intervalPrimes {a b : ℝ} (ha : 0 ≤ a) {p : ℕ} :
    p ∈ intervalPrimes a b ↔ p.Prime ∧ a < p ∧ (p : ℝ) ≤ b := by
  rw [intervalPrimes, mem_filter, mem_Ioc]
  constructor
  · intro ⟨⟨hap,hpb⟩,hp⟩
    have hb : 0 ≤ b := by
      by_contra! h
      rw [Nat.floor_of_nonpos h.le] at hpb
      have := hp.pos
      omega
    exact ⟨hp, (Nat.floor_lt ha).mp hap, (Nat.le_floor_iff hb).mp hpb⟩
  · intro ⟨hp,hap,hpb⟩
    exact ⟨⟨(Nat.floor_lt ha).mpr hap, (Nat.le_floor_iff (ha.trans (hap.le.trans hpb))).mpr hpb⟩,hp⟩

/-- Subtracting two prime prefix sums gives the corresponding interval sum. -/
theorem sum_intervalPrimes {a b : ℝ} (hab : a ≤ b) (f : ℕ → ℝ) :
    (∑ p ∈ intervalPrimes a b, f p) =
      (∑ p ∈ intervalPrimes 0 b, f p) - (∑ p ∈ intervalPrimes 0 a, f p) := by
  let S : ℝ → Finset ℕ := fun x => (Ioc 0 ⌊x⌋₊).filter Nat.Prime
  have hdis : Disjoint (S a) (intervalPrimes a b) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    have hu := (mem_Ioc.mp (mem_filter.mp hp).1).2
    have hl := (mem_Ioc.mp (mem_filter.mp hq).1).1
    omega
  have hsplit : S b = S a ∪ intervalPrimes a b := by
    ext p
    have hfloor : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
    simp only [S, intervalPrimes, mem_filter, mem_Ioc, mem_union]
    by_cases hp : p.Prime
    · simp only [hp, and_true]
      have hp0 := hp.pos
      omega
    · simp [hp]
  have hsum : (∑ p ∈ S b, f p) =
      (∑ p ∈ S a, f p) + (∑ p ∈ intervalPrimes a b, f p) := by
    rw [hsplit, sum_union hdis]
  simpa only [intervalPrimes, Nat.floor_zero] using eq_sub_of_add_eq' hsum.symm

theorem primeMass_eq {a b : ℝ} (hab : a ≤ b) :
    primeMass a b = Real.log (Real.log b) - Real.log (Real.log a) +
      (Mertens.E₂p b - Mertens.E₂p a) := by
  rw [primeMass, sum_intervalPrimes hab]
  simp only [intervalPrimes, Nat.floor_zero, Mertens.sum_prime_div_eq]
  ring

/-- Mertens' error depends on the interval's lower endpoint, even for
parameter-dependent endpoints. -/
theorem primeMass_error {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    |primeMass a b - (Real.log (Real.log b) - Real.log (Real.log a))| ≤
      2 * (Real.log 4 + 6 + Mertens.E₁) / Real.log a := by
  have hapos : 0 < Real.log a := Real.log_pos (by linarith)
  have hblog : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) hab
  have hC : 0 ≤ Real.log 4 + 6 + Mertens.E₁ :=
    by simpa only [zero_mul] using
      (le_div_iff₀ hapos).mp ((abs_nonneg _).trans (Mertens.E₂p.abs_le ha))
  have hsmall : (Real.log 4 + 6 + Mertens.E₁) / Real.log b ≤
      (Real.log 4 + 6 + Mertens.E₁) / Real.log a :=
    div_le_div_of_nonneg_left hC hapos hblog
  have h := abs_sub (Mertens.E₂p b) (Mertens.E₂p a)
  have hh : primeMass a b - (Real.log (Real.log b) - Real.log (Real.log a)) =
      Mertens.E₂p b - Mertens.E₂p a := by rw [primeMass_eq hab]; ring
  rw [hh]
  calc
    _ ≤ _ := h
    _ ≤ (Real.log 4 + 6 + Mertens.E₁) / Real.log a +
        (Real.log 4 + 6 + Mertens.E₁) / Real.log a :=
      add_le_add ((Mertens.E₂p.abs_le (ha.trans hab)).trans hsmall) (Mertens.E₂p.abs_le ha)
    _ = _ := by ring

/-- Reciprocal mass in a power interval, valid also when the exponents move.
The leading term is the logarithm of the ratio of the two exponents. -/
theorem primeMass_rpow_error {z s t : ℝ} (hz : 1 < z) (hs : 0 < s) (hst : s ≤ t)
    (h₂ : 2 ≤ z ^ s) :
    |primeMass (z ^ s) (z ^ t) - Real.log (t / s)| ≤
      2 * (Real.log 4 + 6 + Mertens.E₁) / (s * Real.log z) := by
  have ht := hs.trans_le hst
  have hz0 : 0 < z := by linarith
  have hL := Real.log_pos hz
  have hab := Real.rpow_le_rpow_of_exponent_le hz.le hst
  have he := primeMass_error h₂ hab
  rw [Real.log_rpow hz0, Real.log_rpow hz0, Real.log_mul ht.ne' hL.ne',
    Real.log_mul hs.ne' hL.ne'] at he
  rw [Real.log_div ht.ne' hs.ne']
  convert he using 2
  ring

/-- For the short upper exceptional interval the relative width costs only
(40\eta), in addition to the Mertens error. -/
theorem primeMass_top_exception {z η : ℝ} (hz : 1 < z) (hη : 0 ≤ η)
    (hη' : η ≤ 1 / 40) (h₂ : 2 ≤ z ^ (1 - 20 * η)) :
    primeMass (z ^ (1 - 20 * η)) z ≤
      40 * η + 4 * (Real.log 4 + 6 + Mertens.E₁) / Real.log z := by
  let s : ℝ := 1 - 20 * η
  have hs : 1 / 2 ≤ s := by dsimp [s]; linarith
  have hs' : 0 < s := by linarith
  have hst : s ≤ 1 := by dsimp [s]; linarith
  have hL := Real.log_pos hz
  have hErr := primeMass_rpow_error hz hs' hst h₂
  rw [Real.rpow_one] at hErr
  have hlog : Real.log (1 / s) ≤ 40 * η := by
    have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hs')
    apply h.trans
    rw [sub_le_iff_le_add, div_le_iff₀ hs']
    have hv : 0 ≤ η * (1 - 40 * η) := mul_nonneg hη (by linarith)
    dsimp [s]
    nlinarith
  let C := Real.log 4 + 6 + Mertens.E₁
  have hC : 0 ≤ C := by
    simpa only [zero_mul] using
      (le_div_iff₀ hL).mp ((abs_nonneg _).trans (Mertens.E₂p.abs_le
        (h₂.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hz.le hst))))
  have hE : 2 * C / (s * Real.log z) ≤ 4 * C / Real.log z := by
    apply (div_le_div_iff₀ (mul_pos hs' hL) hL).mpr
    have ha : 2 * C ≤ 4 * C * s := by
      nlinarith [mul_nonneg hC (show 0 ≤ s - 1/2 by linarith)]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right ha hL.le
  exact (sub_le_iff_le_add.mp ((le_abs_self _).trans (hErr.trans hE))).trans
    (by linarith)

open Filter in
/-- The medium primes in the second-endpoint construction carry positive
reciprocal mass uniformly for large cutoffs. -/
theorem primeMass_medium_eventually :
    ∀ᶠ z : ℝ in atTop,
      Real.log (7 / 6) / 2 ≤ primeMass (z ^ (3 / 5 : ℝ)) (z ^ (7 / 10 : ℝ)) := by
  let C := Real.log 4 + 6 + Mertens.E₁
  have hp : 0 < Real.log (7 / 6) / 2 := by
    apply div_pos (Real.log_pos _) (by norm_num)
    norm_num
  have hdiv : Tendsto (fun z : ℝ => 2 * C / ((3 / 5 : ℝ) * Real.log z)) atTop (nhds 0) := by
    have hg : Tendsto (fun z : ℝ => (3 / 5 : ℝ) * Real.log z) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) Real.tendsto_log_atTop
    simpa [div_eq_mul_inv] using hg.inv_tendsto_atTop.const_mul (2 * C)
  have he := hdiv.eventually (gt_mem_nhds hp)
  have h₂ := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3/5)).eventually
    (eventually_ge_atTop 2)
  filter_upwards [he, h₂, eventually_gt_atTop (1 : ℝ)] with z hz hz₂ hz₁
  have hb := primeMass_rpow_error hz₁ (by norm_num : (0:ℝ) < 3/5)
    (by norm_num : (3/5:ℝ) ≤ 7/10) hz₂
  rw [show (7/10:ℝ)/(3/5) = 7/6 by norm_num] at hb
  have hneg := neg_le_abs (primeMass (z ^ (3 / 5 : ℝ)) (z ^ (7 / 10 : ℝ)) - Real.log (7 / 6))
  change 2 * C / ((3 / 5 : ℝ) * Real.log z) < Real.log (7 / 6) / 2 at hz
  linarith [hneg.trans hb]

#print axioms primeMass_rpow_error
#print axioms primeMass_top_exception
#print axioms primeMass_medium_eventually

end KiwiLean.P11a
