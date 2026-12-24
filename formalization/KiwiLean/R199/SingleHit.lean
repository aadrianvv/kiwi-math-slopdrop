import KiwiLean.R199.DyadicCertificate

/-!
# Integers with exactly one marked prime factor, counted with multiplicity

The sets below are disjoint over the distinguished prime. Their
lower bound retains the loss from the floors explicitly. In the
descent it is enough to combine this estimate with the cost of
hitting at least one mark; no independence model is used.
-/

namespace KiwiLean.R199

open Finset Filter Real
noncomputable section

def singleAt (P : Finset ℕ) (N p : ℕ) :=
  multiples (segment N) p \ P.biUnion (fun q => multiples (segment N) (p*q))

def singleHit (P : Finset ℕ) (N : ℕ) := P.biUnion (singleAt P N)

theorem mem_hit {P : Finset ℕ} {N n : ℕ} :
    n ∈ hit P N ↔ n ∈ segment N ∧ ∃ p ∈ P, p ∣ n := by
  constructor
  · intro hn
    obtain ⟨p, hp, mem⟩ := mem_biUnion.mp hn
    exact ⟨(mem_filter.mp mem).1, p, hp, (mem_filter.mp mem).2⟩
  · rintro ⟨hn, p, hp, d⟩
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hn,d⟩⟩

theorem singleHit_subset (P : Finset ℕ) (N : ℕ) : singleHit P N ⊆ hit P N := by
  intro n hn
  obtain ⟨p, hp, mem⟩ := mem_biUnion.mp hn
  exact mem_biUnion.mpr ⟨p, hp, (mem_sdiff.mp mem).1⟩

theorem singleHit_factors {P : Finset ℕ} {N n : ℕ} (pr : ∀ p ∈ P, p.Prime)
    (hn : n ∈ singleHit P N) :
    ∃ p ∈ P, ∃ m ∈ segment N, n = p*m ∧ m ∉ hit P N := by
  obtain ⟨p, hp, mem⟩ := mem_biUnion.mp hn
  obtain ⟨mul, no⟩ := mem_sdiff.mp mem
  obtain ⟨seg, div⟩ := mem_filter.mp mul
  obtain ⟨lo, hi⟩ := mem_Icc.mp seg
  have pos := (pr p hp).pos
  refine ⟨p, hp, n/p, mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd lo div) pos,
    (Nat.div_le_self _ _).trans hi⟩, (Nat.mul_div_cancel' div).symm, ?_⟩
  intro h
  obtain ⟨q, hq, d⟩ := (mem_hit.mp h).2
  exact no (mem_biUnion.mpr ⟨q, hq, mem_filter.mpr ⟨seg,
    (Nat.mul_dvd_mul_left p d).trans (dvd_of_eq (Nat.mul_div_cancel' div))⟩⟩)

private theorem pair_cost (P : Finset ℕ) (N p : ℕ) :
    ((P.biUnion (fun q => multiples (segment N) (p*q))).card : ℝ) ≤
      N * (p:ℝ)⁻¹ * mass P := by
  apply le_trans (Nat.cast_le.mpr card_biUnion_le)
  rw [Nat.cast_sum, mass, mul_sum]
  apply sum_le_sum
  intro q _
  simpa only [Nat.cast_mul, mul_inv, mul_assoc] using multiples_bound N (p*q)

theorem singleHit_lower {P : Finset ℕ} {N : ℕ} (sub : P ⊆ Nat.primesLE N) :
    (N:ℝ) * (mass P - (mass P)^2) - (Nat.primesLE N).card ≤ (singleHit P N).card := by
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
  rw [singleHit, card_biUnion sep, Nat.cast_sum]
  calc
    _ ≤ (∑ p ∈ P, ((multiples (segment N) p).card:ℝ)) - N*mass P*mass P := by
      linarith
    _ = ∑ p ∈ P, (((multiples (segment N) p).card:ℝ) - N*(p:ℝ)⁻¹*mass P) := by
      rw [sum_sub_distrib, ← sum_mul, ← mul_sum]; rfl
    _ ≤ _ := by
      apply sum_le_sum
      intro p _
      have cover : multiples (segment N) p ⊆ singleAt P N p ∪
          P.biUnion (fun q => multiples (segment N) (p*q)) := by
        intro n hn
        by_cases mark : n ∈ P.biUnion (fun q => multiples (segment N) (p*q))
        · exact mem_union_right _ mark
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hn,mark⟩)
      linarith [union_bound cover, pair_cost P N p]

theorem eventually_few_primes {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ((Nat.primesLE N).card : ℝ) ≤ ε*N := by
  have grow : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (show (0:ℝ) < 1 by norm_num)),
    grow.eventually (eventually_ge_atTop ((log 4+1)/ε)), eventually_gt_atTop 1]
    with N bound big gt
  rw [Nat.primesLE_card_eq_primeCounting]
  rw [Nat.floor_natCast] at bound
  apply bound.trans
  rw [div_le_iff₀ (log_pos (by exact_mod_cast gt))]
  have h := (div_le_iff₀ pos).mp big
  linarith [mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ N by positivity)]

end
end KiwiLean.R199
