import KiwiLean.R199.PairPenalty
import KiwiLean.R199.HallLower
import KiwiLean.R199.HallExample

/-!
# The slope of the pair objective at the Hall cutoff

The first variation changes sign at the cutoff up to elementary
Mertens errors. For an extra prime p below the cutoff the gain in
its row mass is bounded below by a quarter of the mass of all
extra primes from p up to the cutoff. The diagonal is included.
-/

namespace KiwiLean.R199.Upper

open Finset Filter Real Mertens
noncomputable section

def Late (N : ℕ) (P : Finset ℕ) : Prop :=
  P ⊆ Nat.primesLE N ∧ ∀ p ∈ P, N < p^3

def B : ℝ := √(exp 1)

theorem one_B : 1 ≤ B := one_le_sqrt.mpr (one_le_exp_iff.mpr (by norm_num))

theorem B_two : B ≤ 2 :=
  (sqrt_le_left (by norm_num)).mpr (by linarith [exp_one_lt_three])

theorem log_B : log B = 1/2 := by rw [B, log_sqrt (exp_pos _).le,log_exp]

theorem cutoff_gt {N : ℕ} (h : 1 < N) : 1 < cutoff N :=
  one_lt_rpow (by exact_mod_cast h) (by positivity)

theorem scale_eq {N : ℕ} (h : 1 < N) : log N / log (cutoff N) = 1+B := by
  have lg := log_pos (show (1:ℝ) < N by exact_mod_cast h)
  have bp := zero_lt_one.trans_le one_B
  change log N / log ((N:ℝ)^((1+B)⁻¹)) = _
  rw [log_rpow (by positivity)]
  field_simp

theorem scale_mul {N : ℕ} (h : 1 < N) : log N = (1+B)*log (cutoff N) :=
  (div_eq_iff (log_pos (cutoff_gt h)).ne').mp (scale_eq h)

theorem square_cutoff {N : ℕ} (h : 1 < N) : cutoff N * cutoff N ≤ N := by
  have cp := zero_lt_one.trans (cutoff_gt h)
  apply (log_le_log_iff (by positivity) (by exact_mod_cast zero_lt_one.trans h)).mp
  rw [log_mul cp.ne' cp.ne']
  linarith [scale_mul h, mul_le_mul_of_nonneg_right one_B (log_pos (cutoff_gt h)).le]

theorem hall_late {N : ℕ} (h : 1 < N) : Late N (largePrimes N) := by
  refine ⟨filter_subset _ _, ?_⟩
  intro p hp
  have off : cutoff N < (p:ℝ) := (mem_filter.mp hp).2
  have hi := (cutoff_cube h.le).trans_lt
    (pow_lt_pow_left₀ off (zero_lt_one.trans (cutoff_gt h)).le (by decide))
  exact_mod_cast hi

theorem row_hall {N p : ℕ} (hp : p.Prime) :
    row N (largePrimes N) p = primes (cutoff N) (N / (p:ℝ)) := by
  have pp : (0:ℝ) < p := by exact_mod_cast hp.pos
  ext q
  rw [row, mem_filter, largePrimes, mem_filter, Nat.mem_primesLE, mem_primes,
    le_div_iff₀ pp, mul_comm (q:ℝ), ← Nat.cast_mul, Nat.cast_le]
  exact ⟨fun h => ⟨h.1.1.2,h.1.2,h.2⟩, fun h =>
    ⟨⟨⟨(Nat.le_mul_of_pos_left _ hp.pos).trans h.2.2,h.1⟩,h.2.1⟩,h.2.2⟩⟩

theorem row_upper {N : ℕ} (hn : 1 < N) {p : ℕ} (hp : p ∈ largePrimes N) :
    mass (row N (largePrimes N) p) ≤ 1/2 + 12/log (cutoff N) := by
  have cp := zero_lt_one.trans (cutoff_gt hn)
  have np : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans hn
  have le : cutoff N ≤ N / (cutoff N) := (le_div_iff₀ cp).mpr (square_cutoff hn)
  have eq : log (N / cutoff N) / log (cutoff N) = B := by
    rw [log_div np.ne' cp.ne', sub_div, scale_eq hn, div_self (log_pos (cutoff_gt hn)).ne']
    ring
  have sub : row N (largePrimes N) p ⊆ primes (cutoff N) (N / cutoff N) := by
    rw [row_hall (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)]
    intro q hq
    obtain ⟨pr,lo,hi⟩ := mem_primes.mp hq
    exact mem_primes.mpr ⟨pr,lo,hi.trans (div_le_div_of_nonneg_left np.le cp
      (mem_filter.mp hp).2.le)⟩
  have bound := (abs_le.mp (harmonic (cutoff_gt hn) le)).2
  rw [eq, log_B] at bound
  have er := div_le_div_of_nonneg_right (by norm_num : (8:ℝ) ≤ 12) (log_pos (cutoff_gt hn)).le
  exact (mass_mono sub).trans (by linarith)

private theorem slope {L y x : ℝ} (ly : 0 < y) (xp : 0 < x)
    (le : x ≤ y) (big : L < 3*x) (eq : L = (1+B)*y) :
    1/2 + ((y/x - 1) + 9/x)/4 - 12/y ≤ log ((L-x)/y) - 8/y := by
  have bp := zero_lt_one.trans_le one_B
  have lower : 2*y ≤ L := by linarith [mul_le_mul_of_nonneg_right one_B ly.le]
  have pos : 0 < L-x := by linarith
  have h := log_le_sub_one_of_pos (div_pos bp (div_pos pos ly))
  rw [log_div bp.ne' (div_pos pos ly).ne', log_B] at h
  have v : B / ((L-x)/y) + (y/x-1)/4 ≤ 1 := by
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr le) (show 0 ≤ 5*x-L by linarith),
      congrArg (fun t => t*x) eq]
  have err : 9/x/4 ≤ 4/y := by field_simp; linarith
  simp only [div_eq_mul_inv] at h v err ⊢
  linarith

theorem row_extra {N : ℕ} (hn : 1 < N) {P : Finset ℕ} (late : Late N P)
    {p : ℕ} (hp : p ∈ P \ largePrimes N) :
    1/2 + mass (tail (P \ largePrimes N) p)/4 - 12/log (cutoff N) ≤
      mass (row N (largePrimes N) p) := by
  let y := cutoff N
  have hy : 1 < y := cutoff_gt hn
  have yp := zero_lt_one.trans hy
  have np : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans hn
  have lo (q : ℕ) (hq : q ∈ P \ largePrimes N) : (q:ℝ) ≤ y :=
    le_of_not_gt fun h => (mem_sdiff.mp hq).2
      (mem_filter.mpr ⟨late.1 (mem_sdiff.mp hq).1,h⟩)
  have pr := Nat.prime_of_mem_primesLE (late.1 (mem_sdiff.mp hp).1)
  have pp : 1 < (p:ℝ) := by exact_mod_cast pr.one_lt
  have nz := zero_lt_one.trans pp
  have cube : log N < 3 * log p := by
    have hc : (N:ℝ) < (p:ℝ)^3 := by exact_mod_cast late.2 p (mem_sdiff.mp hp).1
    simpa only [Real.log_pow,Nat.cast_ofNat] using log_lt_log np hc
  have sub : tail (P \ largePrimes N) p ⊆ insert p (primes p y) := by
    intro q hq
    obtain ⟨mem, le⟩ := mem_filter.mp hq
    rcases le.eq_or_lt with he|lt
    · exact mem_insert.mpr (Or.inl he.symm)
    · exact mem_insert_of_mem (mem_primes.mpr
        ⟨Nat.prime_of_mem_primesLE (late.1 (mem_sdiff.mp mem).1), by exact_mod_cast lt,lo q mem⟩)
  have limit : mass (tail (P \ largePrimes N) p) ≤ log y/log p - 1 + 9/log p := by
    have hi := mass_mono sub
    have notin : p ∉ primes p y := fun h => lt_irrefl _ (mem_primes.mp h).2.1
    have add : mass (insert p (primes p y)) = (p:ℝ)⁻¹ + mass (primes p y) :=
      sum_insert notin
    rw [add] at hi
    have err : (p:ℝ)⁻¹ ≤ 1/log p := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (log_pos pp) (by linarith [log_le_sub_one_of_pos nz])
    have hh := (abs_le.mp (harmonic pp (lo p hp))).2
    have hl := log_le_sub_one_of_pos (div_pos (log_pos hy) (log_pos pp))
    simp only [div_eq_mul_inv] at err hh hl ⊢
    linarith
  have range : y ≤ N/(p:ℝ) :=
    (le_div_iff₀ nz).mpr ((mul_le_mul_of_nonneg_left (lo p hp) yp.le).trans (square_cutoff hn))
  have lower := (abs_le.mp (harmonic hy range)).1
  rw [log_div np.ne' nz.ne'] at lower
  rw [row_hall pr]
  linarith [slope (log_pos hy) (log_pos pp) (log_le_log nz (lo p hp)) cube (scale_mul hn)]

end
end KiwiLean.R199.Upper
