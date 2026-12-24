import ResidueExcessSum
import KiwiLean.P3aConstantFactors
namespace KiwiLean.P3a
open scoped BigOperators Classical

/-- Reforming the positive prime-power indices into residue streams preserves
the total valuation, including a repeated factor divisible by the number of weights. -/
theorem base_prime_fold_of_residue_covers {a p : ℕ} (ha : 0 < a) (hp : p.Prime)
    (B : Finset ℕ) (hz : 0 ∈ B) {k : ℕ} (hk : k ∈ B) (hk0 : k ≠ 0)
    (D : Multiset ℕ) (m : ℕ) (g : Fin a → ℕ → ℕ)
    (hcover : ∀ (r : Fin a) t, coverMass B (g r) t = 1 + D.count (p^(r.val+1+a*t))) :
    FoldSumset (IsCoverExcess B) a
      (B.card*m + (D.map (fun n => if ∃ j : ℕ, n=p^(j+1) then 1 else 0)).sum) := by
  let N := D.toFinset.sup id
  let L := N+B.sup id
  have hn (n : ℕ) (h : n ∈ D) : n ≤ N :=
    Finset.le_sup (f := id) (Multiset.mem_toFinset.mpr h)
  have hL (i : ℕ) (hi : i ∈ B) : N+i ≤ L :=
    Nat.add_le_add_left (Finset.le_sup (f := id) hi) N
  let E (r : Fin a) := ∑ t ∈ Finset.range L, D.count (p^(r.val+1+a*t))
  have hE (r : Fin a) : IsCoverExcess B (E r) := by
    have hu (t : ℕ) (ht : N ≤ t) : coverMass B (g r) t = 1 := by
      rw [hcover]
      have hzero : D.count (p^(r.val+1+a*t)) = 0 := by
        apply Multiset.count_eq_zero_of_notMem
        intro hm
        have h1 := hn _ hm
        have h2 := Nat.lt_pow_self (n := r.val+1+a*t) hp.one_lt
        have h3 := Nat.mul_le_mul_right t (show 1 ≤ a by omega)
        rw [one_mul] at h3
        omega
      rw [hzero]
    have H := weighted_excess_isCoverExcess B hz hk hk0 (g r) N L
      (fun t => by rw [hcover]; omega) hu hL
    simpa only [hcover, Nat.add_sub_cancel_left] using H
  have hsum : (∑ r, E r) = (D.map (fun n => if ∃ j : ℕ, n=p^(j+1) then 1 else 0)).sum := by
    rw [Fin.sum_univ_eq_sum_range (fun r => ∑ t ∈ Finset.range L, D.count (p^(r+1+a*t)))]
    have key := sum_range_by_residue (fun j => D.count (p^(j+1))) a L
    simp_rw [show ∀ r t : ℕ, r + a*t + 1 = r+1+a*t by intro; omega] at key
    rw [←key]
    apply sum_prime_power_counts D hp
    intro n h
    have hm := Nat.mul_le_mul_right L (show 1 ≤ a by omega)
    rw [one_mul] at hm
    have hNL := hL 0 hz
    have hN := hn n h
    omega
  let r0 : Fin a := ⟨0,ha⟩
  refine ⟨fun r => E r + if r = r0 then B.card*m else 0, ?_, ?_⟩
  · intro r
    by_cases h : r = r0
    · simpa only [ite_eq_left h] using isCoverExcess_add_multiple B hz hk hk0 (hE r) m
    · simpa only [ite_eq_right h,add_zero] using hE r
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), hsum, Nat.add_comm]

#print axioms base_prime_fold_of_residue_covers
end KiwiLean.P3a
