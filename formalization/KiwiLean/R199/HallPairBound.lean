import KiwiLean.R199.SingleHit
import KiwiLean.R199.RealSigns

/-!
# A finite lower bound for the Hall–Montgomery example

Keep the product constraint p q ≤ N in the ordered-pair loss.
The diagonal already charges repeated factors. The only other
loss is at most one per prime from the floors.
-/

namespace KiwiLean.R199

open Finset
noncomputable section

private theorem single_large (N : ℕ) :
    singleHit (largePrimes N) N ⊆ extremizer N := by
  let P := largePrimes N
  have pr : ∀ p ∈ P, p.Prime := fun p hp =>
    Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  intro n hn
  have seg := (mem_hit.mp (singleHit_subset _ _ hn)).1
  refine mem_filter.mpr ⟨seg, ?_⟩
  obtain ⟨p, hp, m, hm, rfl, avoid⟩ := singleHit_factors pr hn
  have pos := Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hm).1
  have empty : primeWord P m = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro q hq
    obtain ⟨mem, inP⟩ := mem_primeWord.mp hq
    exact avoid (mem_hit.mpr ⟨hm, q, inP, ((Nat.mem_primeFactorsList pos).mp mem).2⟩)
  change ∑ q ∈ P, (p*m).factorization q = 1
  rw [← primeWord_length, (primeWord_mul P (pr p hp).ne_zero pos).length_eq, empty,
    List.append_nil]
  simp [primeWord, Nat.primeFactorsList_prime (pr p hp), hp]

private theorem pair_upper {N p : ℕ} (hp : p ∈ largePrimes N) :
    ((multiples (segment N) p).card:ℝ) -
        (if (p:ℝ) ≤ N / cutoff N then
          N * ((p:ℝ)⁻¹ * mass ((largePrimes N).filter (fun q : ℕ => (q:ℝ) ≤ N / p)))
        else 0) ≤ (singleAt (largePrimes N) N p).card := by
  let P := largePrimes N
  let Q := P.filter (fun q : ℕ => (q:ℝ) ≤ N / p)
  let A := fun q => multiples (segment N) (p*q)
  have cover : multiples (segment N) p ⊆ singleAt P N p ∪ P.biUnion A := by
    intro n hn
    by_cases h : n ∈ P.biUnion A
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hn,h⟩)
  have prime := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  have pos : 0 < (p:ℝ) := by exact_mod_cast prime.pos
  have cp : 0 < cutoff N := by
    have np := prime.pos.trans_le (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1
    unfold cutoff
    positivity
  have restrict {n q : ℕ} (hq : q ∈ P) (hn : n ∈ A q) :
      q ∈ Q ∧ (p:ℝ) ≤ N / cutoff N := by
    obtain ⟨mem, div⟩ := mem_filter.mp hn
    obtain ⟨lo, hi⟩ := mem_Icc.mp mem
    have le : (p:ℝ)*q ≤ N := by exact_mod_cast (Nat.le_of_dvd lo div).trans hi
    have lower : cutoff N < (q:ℝ) := (mem_filter.mp hq).2
    exact ⟨mem_filter.mpr ⟨hq, (le_div_iff₀ pos).mpr (by rwa [mul_comm])⟩,
      (le_div_iff₀ cp).mpr ((mul_le_mul_of_nonneg_left lower.le pos.le).trans le)⟩
  have cost := union_bound cover
  split
  · have sub : P.biUnion A ⊆ Q.biUnion A := by
      intro n hn
      obtain ⟨q, hq, mem⟩ := mem_biUnion.mp hn
      exact mem_biUnion.mpr ⟨q, (restrict hq mem).1, mem⟩
    have loss : ((P.biUnion A).card:ℝ) ≤ N*((p:ℝ)⁻¹ * mass Q) := by
      apply le_trans (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le))
      rw [Nat.cast_sum, mass, mul_sum, mul_sum]
      apply sum_le_sum
      intro q _
      simpa only [A, Nat.cast_mul, mul_inv] using multiples_bound N (p*q)
    linarith
  · rename_i h
    have empty : P.biUnion A = ∅ := by
      apply eq_empty_of_forall_notMem
      intro n hn
      obtain ⟨q, hq, mem⟩ := mem_biUnion.mp hn
      exact h (restrict hq mem).2
    rw [empty,card_empty,Nat.cast_zero,add_zero] at cost
    rwa [sub_zero]

theorem hall_pair_lower (N : ℕ) :
    (N:ℝ) * mass (largePrimes N) - (Nat.primesLE N).card -
      N * (∑ p ∈ (largePrimes N).filter (fun p : ℕ => (p:ℝ) ≤ N / cutoff N),
        (p:ℝ)⁻¹ * mass ((largePrimes N).filter (fun q : ℕ => (q:ℝ) ≤ N / p))) ≤
      (extremizer N).card := by
  let P := largePrimes N
  have sub : P ⊆ Nat.primesLE N := filter_subset _ _
  have sep : Set.PairwiseDisjoint (P : Set ℕ) (singleAt P N) := by
    intro p hp q hq diff
    apply disjoint_left.mpr
    intro n h₁ h₂
    obtain ⟨mem, no⟩ := mem_sdiff.mp h₁
    obtain ⟨seg, d⟩ := mem_filter.mp mem
    have cop := (Nat.coprime_primes (Nat.prime_of_mem_primesLE (sub hp))
      (Nat.prime_of_mem_primesLE (sub hq))).mpr diff
    have div : p*q ∣ n := cop.mul_dvd_of_dvd_of_dvd d
      (mem_filter.mp (mem_sdiff.mp h₂).1).2
    exact no (mem_biUnion.mpr ⟨q, hq, mem_filter.mpr ⟨seg, div⟩⟩)
  have low := weight_lower (N:ℝ) P
  rw [Nat.floor_natCast, weight_sum] at low
  have floor := Nat.cast_le (α := ℝ) |>.mpr (card_le_card sub)
  apply le_trans _ (Nat.cast_le.mpr (card_le_card (single_large N)))
  rw [singleHit, card_biUnion sep, Nat.cast_sum]
  have first : (N:ℝ) * mass (largePrimes N) - (Nat.primesLE N).card ≤
      ∑ p ∈ P, ((multiples (segment N) p).card:ℝ) := by linarith
  apply le_trans (sub_le_sub_right first _)
  rw [sum_filter, mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro p hp
  rw [mul_ite, mul_zero]
  exact pair_upper hp

end
end KiwiLean.R199
