import KiwiLean.R199.HallExample

/-!
# R199 §9: prime discrepancy controls the whole negative fibre

The first estimate is finite: the fraction of integers in [N] on which
the signs differ is at most the reciprocal sum of the primes on which
they differ. No distribution or prime-counting theorem is used.
-/

namespace KiwiLean.R199

open Finset
open scoped Classical
noncomputable section

namespace Sign

variable (h g : Sign)

def badPrimes (N : ℕ) := (Nat.primesLE N).filter fun p => h.value p ≠ g.value p

def badIntegers (N : ℕ) := (segment N).filter fun n => h.value n ≠ g.value n

theorem agree_of_prime_agreement {n : ℕ} (hn : 0 < n)
    (hag : ∀ p : ℕ, Nat.Prime p → p ∣ n → h.value p = g.value p) :
    h.value n = g.value n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h₁ : n = 1
    · rw [h₁,h.one,g.one]
    obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd h₁
    have hm := Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos
    have hd : n / p ∣ n := ⟨p,(Nat.mul_comm _ p).trans (Nat.mul_div_cancel' hpn) |>.symm⟩
    have he := ih _ (Nat.div_lt_self hn hp.one_lt) hm
      (fun q hq hqd => hag q hq (hqd.trans hd))
    calc
      _ = h.value (p*(n/p)) := congrArg _ (Nat.mul_div_cancel' hpn).symm
      _ = g.value (p*(n/p)) := by
        rw [h.mul _ _ hp.ne_zero hm.ne',g.mul _ _ hp.ne_zero hm.ne',hag p hp hpn,he]
      _ = _ := congrArg _ (Nat.mul_div_cancel' hpn)

theorem discrepancy_bound (N : ℕ) :
    ((h.badIntegers g N).card : ℝ) ≤ N * mass (h.badPrimes g N) := by
  have sub : h.badIntegers g N ⊆ (h.badPrimes g N).biUnion (multiples (segment N)) := by
    intro n hn
    obtain ⟨hseg,hne⟩ := mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hseg
    by_contra hb
    apply hne
    refine agree_of_prime_agreement h g h₁ fun p hp hpn => ?_
    by_contra hd
    exact hb (mem_biUnion.mpr ⟨p,mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd h₁ hpn).trans h₂,hp⟩,hd⟩,
      mem_filter.mpr ⟨hseg,hpn⟩⟩)
  apply (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)).trans
  rw [Nat.cast_sum,mass,mul_sum]
  refine sum_le_sum fun p _ => ?_
  have hcard := multiples_card (N:ℝ) p
  rw [Nat.floor_natCast] at hcard
  rw [hcard,← div_eq_mul_inv]
  exact Nat.floor_le (by positivity)

theorem neg_sdiff_bound (N : ℕ) :
    (((h.negative N) \ (g.negative N)).card : ℝ) ≤ N * mass (h.badPrimes g N) := by
  apply le_trans _ (discrepancy_bound h g N)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hh,hg⟩ := mem_sdiff.mp hn
  obtain ⟨hseg,hneg⟩ := (h.mem_negative).mp hh
  exact mem_filter.mpr ⟨hseg,fun he => hg ((g.mem_negative).mpr ⟨hseg,he ▸ hneg⟩)⟩

theorem mean_mul {N : ℕ} (hn : 0 < N) : h.mean N * N =
    (h.positive N).card - ((h.negative N).card : ℝ) := by
  rw [mean_eq,div_mul_cancel₀ _ (by positivity)]

theorem card_real (N : ℕ) :
    ((h.positive N).card : ℝ) + (h.negative N).card = N := by
  exact_mod_cast h.card_add N

theorem mean_mul_pos {N : ℕ} (hn : 0 < N) :
    h.mean N * N = 2 * (h.positive N).card - (N:ℝ) := by
  rw [mean_mul h hn]
  linarith [card_real h N]

theorem mean_mul_neg {N : ℕ} (hn : 0 < N) :
    h.mean N * N = (N:ℝ) - 2 * (h.negative N).card := by
  rw [mean_mul h hn]
  linarith [card_real h N]

end Sign

end
end KiwiLean.R199
