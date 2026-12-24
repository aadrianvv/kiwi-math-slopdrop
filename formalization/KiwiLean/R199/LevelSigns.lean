import KiwiLean.R199.SingleHit
import KiwiLean.R199.RealSigns

/-!
# Descending one dyadic level with only two signs

At level j+1 first power all labels of order dividing 2^(j+1)
by 2^j. They are then real. The larger-order primes are all set
to the *same* fair sign: independence is unnecessary because the
only gain we use is on integers with exactly one such factor.
Every step refers to the original phase, not to the result of a
preceding randomization.
-/

namespace KiwiLean.R199

open Finset
noncomputable section

def Sign.mark (S : Finset ℕ) : Sign where
  value n := (-1:ℝ)^(primeWord S n).length
  unit n := by
    rcases Nat.even_or_odd (primeWord S n).length with h|h
    · exact Or.inl h.neg_one_pow
    · exact Or.inr h.neg_one_pow
  mul m n hm hn := by
    rw [(primeWord_mul S hm hn).length_eq, List.length_append, pow_add]

theorem Sign.mark_prime (S : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    (mark S).value p = if p ∈ S then -1 else 1 := by
  by_cases mem : p ∈ S <;> simp [mark, primeWord, Nat.primeFactorsList_prime hp, mem]

def Sign.asPhase (h : Sign) : Phase where
  value n := (h.value n : ℂ)
  unit n := by rcases h.unit n with he|he <;> simp [he]
  mul m n hm hn := by rw [h.mul _ _ hm hn, Complex.ofReal_mul]

namespace Phase

def powered (g : Phase) (q : ℕ) : Phase where
  value n := g.value n ^ q
  unit n := by rw [norm_pow, g.unit, one_pow]
  mul m n hm hn := by rw [g.mul _ _ hm hn, mul_pow]

theorem prime_agreement {f g : Phase} {n : ℕ} (nz : n ≠ 0)
    (same : ∀ p : ℕ, p.Prime → p ∣ n → f.value p = g.value p) :
    f.value n = g.value n := by
  rw [f.factors nz, g.factors nz]
  exact congrArg List.prod (List.map_congr_left fun p hp =>
    same p ((Nat.mem_primeFactorsList nz).mp hp).1 ((Nat.mem_primeFactorsList nz).mp hp).2)

theorem one_of_avoids (g : Phase) {n N : ℕ} (hn : n ∈ segment N)
    (avoid : n ∉ hit (g.support N) N) : g.value n = 1 := by
  have pos := (mem_Icc.mp hn).1
  have nz := Nat.one_le_iff_ne_zero.mp pos
  rw [g.factors nz]
  apply List.prod_eq_one
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  obtain ⟨pr, d⟩ := (Nat.mem_primeFactorsList nz).mp hp
  have mp : p ∈ Nat.primesLE N :=
    Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd pos d).trans (mem_Icc.mp hn).2, pr⟩
  by_contra ne
  exact avoid (mem_hit.mpr ⟨hn, p, mem_filter.mpr ⟨mp, ne⟩, d⟩)

/-- Primes up to N at which the label's order does not divide 2^j. -/
def level (g : Phase) (N j : ℕ) := (g.powered (2^j)).support N

theorem mem_level {g : Phase} {N j p : ℕ} :
    p ∈ g.level N j ↔ p ∈ Nat.primesLE N ∧ g.value p ^ (2^j : ℕ) ≠ 1 :=
  mem_filter

theorem level_sub (g : Phase) (N j : ℕ) : g.level N j ⊆ Nat.primesLE N := filter_subset _ _

theorem level_step (g : Phase) (N j : ℕ) :
    g.level N (j+1) ⊆ g.level N j := by
  intro p hp
  obtain ⟨mem, ne⟩ := mem_level.mp hp
  apply mem_level.mpr
  refine ⟨mem, fun eq => ne ?_⟩
  rw [pow_succ, pow_mul, eq, one_pow]

def Represents (g : Phase) (N j : ℕ) (h : Sign) : Prop :=
  g.level N j \ g.level N (j+1) ⊆ h.negPrimes N ∧
  ∀ n ∈ segment N, n ∉ hit (g.level N (j+1)) N →
    (h.value n : ℂ) = g.value n ^ (2^j : ℕ)

theorem represents_mark {g : Phase} {N j : ℕ} {S : Finset ℕ}
    (lo : g.level N j \ g.level N (j+1) ⊆ S) (hi : S ⊆ g.level N j) :
    g.Represents N j (Sign.mark S) := by
  constructor
  · intro p hp
    have mem := g.level_sub N j (mem_sdiff.mp hp).1
    exact mem_filter.mpr ⟨mem, by
      rw [Sign.mark_prime S (Nat.prime_of_mem_primesLE mem), ite_eq_left (lo hp)]⟩
  intro n hn avoid
  have pos := (mem_Icc.mp hn).1
  change (Sign.mark S).asPhase.value n = (g.powered (2^j)).value n
  apply prime_agreement (Nat.one_le_iff_ne_zero.mp pos)
  intro p pr d
  have mp : p ∈ Nat.primesLE N :=
    Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd pos d).trans (mem_Icc.mp hn).2, pr⟩
  have clean : p ∉ g.level N (j+1) := fun hp => avoid (mem_hit.mpr ⟨hn,p,hp,d⟩)
  have he : (g.value p ^ (2^j : ℕ)) ^ 2 = 1 := by
    rw [← pow_mul, ← pow_succ]
    exact of_not_not fun h => clean (mem_level.mpr ⟨mp, h⟩)
  change ((Sign.mark S).value p : ℂ) = g.value p ^ (2^j : ℕ)
  rw [Sign.mark_prime S pr]
  rcases sq_eq_one_iff.mp he with plus|minus
  · have notS : p ∉ S := fun hs => (mem_level.mp (hi hs)).2 plus
    rw [ite_eq_right notS, plus, Complex.ofReal_one]
  · have inS := lo (mem_sdiff.mpr ⟨mem_level.mpr ⟨mp,
      show g.value p ^ (2^j : ℕ) ≠ 1 by rw [minus]; norm_num⟩,clean⟩)
    rw [ite_eq_left inS, minus, Complex.ofReal_neg, Complex.ofReal_one]

theorem single_nontrivial {g : Phase} {n N j : ℕ}
    (hn : n ∈ singleHit (g.level N j) N) : g.value n ^ (2^j : ℕ) ≠ 1 := by
  have pr : ∀ p ∈ g.level N j, p.Prime := fun p hp =>
    Nat.prime_of_mem_primesLE (g.level_sub N j hp)
  obtain ⟨p, hp, m, hm, rfl, avoid⟩ := singleHit_factors pr hn
  have he : g.value m ^ (2^j : ℕ) = 1 := (g.powered (2^j)).one_of_avoids hm avoid
  rw [g.mul _ _ (pr p hp).ne_zero (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hm).1),
    mul_pow, he, mul_one]
  exact (mem_level.mp hp).2

theorem signs (g : Phase) (N j : ℕ) :
    ∃ h k : Sign, g.Represents N j h ∧ g.Represents N j k ∧
      ∀ n ∈ singleHit (g.level N (j+1)) N, k.value n = -h.value n := by
  let L := g.level N j
  let B := g.level N (j+1)
  have h : g.Represents N j (Sign.mark (L \ B)) := represents_mark Subset.rfl sdiff_subset
  have k : g.Represents N j (Sign.mark L) := represents_mark sdiff_subset Subset.rfl
  refine ⟨_, _, h, k, ?_⟩
  intro n hn
  have pr : ∀ p ∈ B, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (g.level_sub _ _ hp)
  obtain ⟨p, hp, m, hm, rfl, avoid⟩ := singleHit_factors pr hn
  have pos := Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hm).1
  have same := Complex.ofReal_injective
    ((k.2 m hm avoid).trans (h.2 m hm avoid).symm)
  have plus : p ∉ L \ B := fun he => (mem_sdiff.mp he).2 hp
  rw [Sign.mul _ _ _ (pr p hp).ne_zero pos, Sign.mul _ _ _ (pr p hp).ne_zero pos,
    Sign.mark_prime _ (pr p hp), Sign.mark_prime _ (pr p hp),
    ite_eq_left (g.level_step N j hp), ite_eq_right plus, same, neg_one_mul, one_mul]

end Phase
end
end KiwiLean.R199
