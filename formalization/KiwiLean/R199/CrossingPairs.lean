import KiwiLean.R199.CrossingBounds
import KiwiLean.R199.PairObjective

/-!
# Comparing ordered-pair mass with a terminal interval of primes

Among subsets of primes up to y of prescribed reciprocal mass, the
last interval minimizes the weight of pairs with product at most X.
The comparison costs only the difference in total reciprocal masses.
-/

namespace KiwiLean.R199.Crossing

open Finset Real Mertens Upper
noncomputable section

def ref (y : ℝ) := primes (scale y a) y

theorem a_pos : 0 < a := exp_pos _
theorem a_lt_one : a < 1 := exp_lt_one_iff.mpr (by norm_num)
theorem a_half : 1/2 < a := by
  apply (log_lt_iff_lt_exp (by norm_num)).mp
  rw [log_div one_ne_zero (by norm_num),log_one]
  linarith [log_two_gt_d9]

theorem scale_add (y t s : ℝ) : scale y (t+s) = scale y t * scale y s := by
  rw [scale,mul_add,exp_add]; rfl

theorem scale_one {y : ℝ} (yp : 0 < y) : scale y 1 = y := by
  rw [scale,mul_one,exp_log yp]

theorem scale_pos (y t : ℝ) : 0 < scale y t := exp_pos _

theorem scale_inc {y t s : ℝ} (hy : 1 < y) (le : t ≤ s) : scale y t ≤ scale y s :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_left le (log_pos hy).le)

theorem ref_sub (y : ℝ) : ref y ⊆ Nat.primesLE ⌊y⌋₊ := filter_subset _ _

theorem row_initial {X : ℝ} {Q : Finset ℕ} (pr : ∀ p ∈ Q, p.Prime)
    {p : ℕ} (pos : 0 < p) : row ⌊X⌋₊ Q p = initial Q (X/p) := by
  ext q
  rw [row,initial,mem_filter,mem_filter]
  have pp : (0:ℝ) < p := by exact_mod_cast pos
  constructor
  · rintro ⟨mem,le⟩
    exact ⟨mem,(le_div_iff₀ pp).mpr (by
      rw [mul_comm,← Nat.cast_mul]
      exact (Nat.le_floor_iff' (Nat.mul_ne_zero pos.ne' (pr q mem).ne_zero)).mp le)⟩
  · rintro ⟨mem,le⟩
    apply And.intro mem
    apply Nat.le_floor
    rw [Nat.cast_mul,mul_comm]
    exact (le_div_iff₀ pp).mp le

theorem I₂_pair {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime) (X : ℝ) :
    I₂ P X = 4*pair ⌊X⌋₊ P P := by
  unfold I₂ pair
  congr 1
  apply sum_congr rfl
  intro p hp
  rw [row_initial pr (pr p hp).pos]

theorem pair_upper_mass (P Q : Finset ℕ) (N : ℕ) : pair N P Q ≤ mass P * mass Q := by
  rw [pair,mass,sum_mul]
  apply sum_le_sum
  intro p _
  exact mul_le_mul_of_nonneg_left (mass_mono (filter_subset _ _)) (by positivity)

theorem I₂_cap {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime) (X : ℝ) :
    I₂ P X ≤ (2*mass P)^2 := by
  rw [I₂_pair pr]
  linarith [pair_upper_mass P P ⌊X⌋₊]

private theorem prefix_compare {P : Finset ℕ} {y δ : ℝ}
    (sub : P ⊆ Nat.primesLE ⌊y⌋₊) (dp : 0 ≤ δ)
    (close : mass (ref y) ≤ mass P + δ) (x : ℝ) :
    mass (initial (ref y) x) ≤ mass (initial P x) + δ := by
  by_cases le : x ≤ scale y a
  · have empty : initial (ref y) x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro q hq
      obtain ⟨mem,hi⟩ := mem_filter.mp hq
      exact (mem_primes.mp mem).2.1.not_ge (hi.trans le)
    rw [empty, mass, sum_empty]
    exact add_nonneg (mass_nonneg _) dp
  have large := lt_of_not_ge le
  have diff : P \ initial P x ⊆ ref y \ initial (ref y) x := by
    intro q hq
    obtain ⟨mem,no⟩ := mem_sdiff.mp hq
    have low : x < q := lt_of_not_ge fun h => no (mem_filter.mpr ⟨mem,h⟩)
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨sub mem,large.trans low⟩,
      fun h => low.not_ge (mem_filter.mp h).2⟩
  have h := mass_mono diff
  unfold mass at h close ⊢
  unfold initial at h ⊢
  rw [sum_sdiff_eq_sub (filter_subset _ _), sum_sdiff_eq_sub (filter_subset _ _)] at h
  linarith

theorem I₂_min {P : Finset ℕ} {y δ : ℝ}
    (sub : P ⊆ Nat.primesLE ⌊y⌋₊) (dp : 0 ≤ δ)
    (close : mass (ref y) ≤ mass P + δ) (X : ℝ) :
    I₂ (ref y) X - 4*δ*(mass P + mass (ref y)) ≤ I₂ P X := by
  have pr : ∀ p ∈ P, p.Prime := fun _ h => Nat.prime_of_mem_primesLE (sub h)
  have rr : ∀ p ∈ ref y, p.Prime := fun _ h => Nat.prime_of_mem_primesLE (ref_sub y h)
  have comp (A : Finset ℕ) (ap : ∀ p ∈ A, p.Prime) :
      pair ⌊X⌋₊ A (ref y) ≤ pair ⌊X⌋₊ A P + δ*mass A := by
    rw [pair,pair,mass,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    rw [row_initial rr (ap p hp).pos,row_initial pr (ap p hp).pos,
      mul_comm δ, ← mul_add]
    exact mul_le_mul_of_nonneg_left (prefix_compare sub dp close _) (by positivity)
  have left := comp _ rr
  rw [pair_comm _ _ P] at left
  rw [I₂_pair pr,I₂_pair rr]
  linarith [comp _ pr]

theorem I₂_max {P : Finset ℕ} {y : ℝ} (sub : P ⊆ Nat.primesLE ⌊y⌋₊) (X : ℝ) :
    I₂ P X ≤ I₂ (ref y) X + 2*tau P y*(2*mass P) - (tau P y)^2 := by
  let A := initial P (scale y a)
  let L := P \ A
  have disj : Disjoint A L := disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h
  have whole : A ∪ L = P := union_sdiff_of_subset (filter_subset _ _)
  have large : L ⊆ ref y := by
    intro q hq
    obtain ⟨mem,no⟩ := mem_sdiff.mp hq
    exact mem_filter.mpr ⟨sub mem,lt_of_not_ge fun h => no (mem_filter.mpr ⟨mem,h⟩)⟩
  have pm : pair ⌊X⌋₊ L L ≤ pair ⌊X⌋₊ (ref y) (ref y) :=
    (pair_mono large _ _).trans (by rw [pair_comm]; exact pair_mono large _ _)
  have eq : pair ⌊X⌋₊ P P = pair ⌊X⌋₊ A P + pair ⌊X⌋₊ L A + pair ⌊X⌋₊ L L := by
    rw [add_assoc, ← pair_right disj, whole, ← pair_left disj, whole]
  have ma : mass P = mass A + mass L := by rw [← mass_union disj,whole]
  rw [I₂_pair (fun _ h => Nat.prime_of_mem_primesLE (sub h)),
      I₂_pair (fun _ h => Nat.prime_of_mem_primesLE (ref_sub y h))]
  have ta : tau P y = 2*mass A := rfl
  rw [ta]
  linarith [pair_upper_mass A P ⌊X⌋₊, pair_upper_mass L A ⌊X⌋₊,
    congrArg (fun z => z*mass A) ma]

end
end KiwiLean.R199.Crossing
