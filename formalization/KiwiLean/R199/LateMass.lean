import KiwiLean.R199.HallRows

/-!
# Uniform mass estimates in the two large-prime bands
-/

namespace KiwiLean.R199.Upper

open Finset Filter Real Mertens
noncomputable section

def base (N : ℕ) := exp (log N/3)

theorem base_grows : Tendsto (fun N : ℕ => base N) atTop atTop :=
  tendsto_exp_atTop.comp
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num : (0:ℝ) < 3))

theorem cutoff_log_grows : Tendsto (fun N : ℕ => log (cutoff N)) atTop atTop := by
  have pos : 0 < 1 + √(exp 1) := by positivity
  have grow : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine Tendsto.congr' ?_ (grow.atTop_div_const pos)
  filter_upwards [eventually_gt_atTop 1] with N hn
  rw [scale_mul hn]
  exact mul_div_cancel_left₀ _ pos.ne'

theorem Late.above {N : ℕ} (hn : 1 < N) {P : Finset ℕ} (late : Late N P)
    {p : ℕ} (hp : p ∈ P) : base N < p := by
  have pos : 0 < (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE (late.1 hp)).pos
  have cube : (N:ℝ) < (p:ℝ)^3 := by exact_mod_cast late.2 p hp
  have lt := log_lt_log (show (0:ℝ) < N by exact_mod_cast zero_lt_one.trans hn) cube
  rw [log_pow, Nat.cast_ofNat] at lt
  exact (lt_log_iff_exp_lt pos).mp (by linarith)

theorem Late.mass_bound {N : ℕ} (hn : 1 < N) (big : 8 ≤ log (base N))
    {P : Finset ℕ} (late : Late N P) : mass P ≤ 3 := by
  have lp : 0 < log N := log_pos (by exact_mod_cast hn)
  have bp : 1 < base N := one_lt_exp_iff.mpr (by positivity)
  have le : base N ≤ N := (le_log_iff_exp_le (by exact_mod_cast zero_lt_one.trans hn)).mp (by linarith)
  have sub : P ⊆ primes (base N) N := by
    intro p hp
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp (late.1 hp)
    exact mem_primes.mpr ⟨prime,late.above hn hp,by exact_mod_cast le⟩
  have eq : log N / log (base N) = 3 := by rw [base, log_exp]; field_simp
  have lim := (abs_le.mp (harmonic bp le)).2
  rw [eq] at lim
  have err := (div_le_one (log_pos bp)).mpr big
  exact (mass_mono sub).trans
    (by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)])

private theorem log_ratio : log (3/2) < 42/100 := by
  have eq : (3/2:ℝ)*(3/2) = 9/8*2 := by norm_num
  have h := congrArg log eq
  rw [log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num)] at h
  linarith [log_two_lt_d9, log_le_sub_one_of_pos (show 0 < (9:ℝ)/8 by norm_num)]

theorem Late.low_bound {N : ℕ} (hn : 1 < N) (big : 800 ≤ log (base N))
    {P : Finset ℕ} (late : Late N P) : mass (low N P) ≤ 9/20 := by
  let z := exp (log N/2)
  have lp : 0 < log N := log_pos (by exact_mod_cast hn)
  have bp : 1 < base N := one_lt_exp_iff.mpr (by positivity)
  have le : base N ≤ z := Real.exp_le_exp.mpr (by linarith)
  have sub : low N P ⊆ primes (base N) z := by
    intro p hp
    obtain ⟨mem,sq⟩ := mem_filter.mp hp
    have pr := Nat.prime_of_mem_primesLE (late.1 mem)
    have pp : (0:ℝ) < p := by exact_mod_cast pr.pos
    have hi : (p:ℝ)*p ≤ N := by exact_mod_cast sq
    have est := log_le_log (by positivity) hi
    rw [log_mul pp.ne' pp.ne'] at est
    exact mem_primes.mpr ⟨pr,late.above hn mem,(log_le_iff_le_exp pp).mp (by linarith)⟩
  have eq : log z / log (base N) = 3/2 := by
    rw [base, log_exp, log_exp]
    field_simp
  have lim := (abs_le.mp (harmonic bp le)).2
  rw [eq] at lim
  have err : 8 / log (base N) ≤ 1/100 := (div_le_iff₀ (log_pos bp)).mpr (by linarith)
  exact (mass_mono sub).trans (by linarith [log_ratio])

theorem hall_penalty {N : ℕ} (hn : 1 < N) (big : 800 ≤ log (base N))
    {P : Finset ℕ} (late : Late N P) :
    objective N P + (mass (P \ largePrimes N))^2/4 +
      (mass (P \ largePrimes N) - mass (low N (largePrimes N \ P)))^2 +
      mass (high N (largePrimes N \ P))/10 ≤
        objective N (largePrimes N) + 6*(12/log (cutoff N)) := by
  let T := largePrimes N
  have all : Late N (P ∪ T) := by
    refine ⟨union_subset late.1 (hall_late hn).1, ?_⟩
    intro p hp
    exact (mem_union.mp hp).elim (late.2 p) ((hall_late hn).2 p)
  have top := all.low_bound hn big
  have sm : ∀ p ∈ P \ T, p*p ≤ N := by
    intro p hp
    obtain ⟨mem, no⟩ := mem_sdiff.mp hp
    have le : (p:ℝ) ≤ cutoff N :=
      le_of_not_gt fun h => no (mem_filter.mpr ⟨late.1 mem, h⟩)
    have cp := zero_lt_one.trans (cutoff_gt hn)
    exact_mod_cast (mul_le_mul le le (by positivity) cp.le).trans (square_cutoff hn)
  have sub : (P \ T) ∪ low N T ⊆ low N (P ∪ T) := by
    intro p hp
    rcases mem_union.mp hp with extra|miss
    · exact mem_filter.mpr ⟨mem_union_left _ (mem_sdiff.mp extra).1, sm _ extra⟩
    · exact mem_filter.mpr ⟨mem_union_right _ (mem_filter.mp miss).1,(mem_filter.mp miss).2⟩
  have apart : Disjoint (P \ T) (low N T) :=
    disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp hp).2 (mem_filter.mp hq).1
  have small := (mass_mono sub).trans top
  rw [mass_union apart] at small
  have rem : low N (T \ P) ⊆ low N T := filter_subset_filter _ sdiff_subset
  have lp := log_pos (cutoff_gt hn)
  exact penalty (by positivity) sm small (by linarith [mass_mono rem])
    (fun _ hp => row_extra hn late hp) (fun _ hp => row_upper hn hp)

end
end KiwiLean.R199.Upper
