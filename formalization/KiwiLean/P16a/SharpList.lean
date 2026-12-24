module

public import KiwiLean.P16a.PrimesGrowth
public import Mathlib.NumberTheory.Primorial

/-! Ordering an interval of prime indices by alternating its ends.
Only the paired prime-count inequality depends on the desired precision. -/
@[expose] public section

namespace KiwiLean.P16a
open Finset Filter Real
open scoped Nat.Prime

namespace SharpList

/-- Elementary upper bound from the primorial, separating off the
primes below the square root. -/
private lemma upper {m : ℕ} (hm : 1 < (m:ℝ)) (hsmall : log m ≤ log 2 * √(m:ℝ)) :
    (π m:ℝ) * log m ≤ 5 * log 2 * m := by
  have hm' := zero_lt_one.trans hm
  have hh : (primorial m : ℝ) ≤ (4:ℝ)^m := by exact_mod_cast primorial_le_four_pow m
  have hl := log_le_log (Nat.cast_pos.mpr (primorial_pos m)) hh
  rw [primorial_eq_prod_primesLE, Nat.cast_prod, log_prod (f := fun p : ℕ => (p:ℝ))
    (fun p hp => (Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp).pos : (0:ℝ) < p).ne'),
    log_pow,show log 4 = 2*log 2 by rw [show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat]] at hl
  let S := (Nat.primesLE m).filter fun p : ℕ => (p:ℝ) ≤ √(m:ℝ)
  have hc : (S.card:ℝ) ≤ √(m:ℝ) := by
    have hs : S ⊆ Icc 1 ⌊√(m:ℝ)⌋₊ := by
      intro p hp
      obtain ⟨hp,hle⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).pos,Nat.le_floor hle⟩
    have hcard : S.card ≤ ⌊√(m:ℝ)⌋₊ := by simpa using card_le_card hs
    exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (sqrt_nonneg _))
  have hs : ∑ _ ∈ Nat.primesLE m, log m ≤
      ∑ p ∈ Nat.primesLE m, (2 * log p + if (p:ℝ) ≤ √(m:ℝ) then log m else 0) := by
    refine sum_le_sum fun p _ => ?_
    split
    · linarith only [log_natCast_nonneg p]
    · rename_i h
      have hh := log_le_log (sqrt_pos_of_pos hm') (le_of_not_ge h)
      rw [log_sqrt hm'.le] at hh
      linarith only [hh]
  rw [sum_const,nsmul_eq_mul,Nat.primesLE_card_eq_primeCounting,sum_add_distrib,
    ← mul_sum,← sum_filter,sum_const,nsmul_eq_mul] at hs
  have hu := mul_le_mul hc hsmall (log_pos hm).le (sqrt_nonneg _)
  rw [← mul_assoc,mul_comm (√(m:ℝ)) (log 2),mul_assoc,← sq,sq_sqrt hm'.le] at hu
  linarith only [hu,hs,hl]

/-- The first twice π(m) primes all lie at most 100m for large m. -/
private lemma twice : ∀ᶠ m : ℕ in atTop, 2 * π m ≤ π (100*m) := by
  have h₂ := log_pos (show (1:ℝ)<2 by norm_num)
  have hs := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).bound h₂
  filter_upwards [eventually_ge_atTop 100,tendsto_natCast_atTop_atTop.eventually hs]
    with m hm h
  have hm' : 100 ≤ (m:ℝ) := by exact_mod_cast hm
  have hm₁ : 1 < (m:ℝ) := by linarith
  have hm₀ := zero_lt_one.trans hm₁
  rw [← sqrt_eq_rpow,norm_eq_abs,norm_eq_abs,abs_of_pos (log_pos hm₁),
    abs_of_nonneg (sqrt_nonneg _)] at h
  have hu := upper hm₁ h
  have hl := primeCounting_mul_log_lower (show 8 ≤ (100:ℝ)*m by linarith)
  rw [show ⌊(100:ℝ)*m⌋₊ = 100*m by exact_mod_cast Nat.floor_natCast (R := ℝ) (100*m)] at hl
  have hh : log (100*(m:ℝ)) ≤ 2*log m := by
    rw [log_mul (by norm_num) hm₀.ne']
    linarith only [log_le_log (by norm_num : (0:ℝ) < 100) hm']
  apply (Nat.cast_le (α := ℝ)).mp
  apply (mul_le_mul_iff_left₀ (log_pos (show (1:ℝ)<100*m by linarith))).mp
  push_cast
  linarith only [hu,hl,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (π m)),
    mul_pos hm₀ h₂]

/-- Offsets from the lower end, read alternately from the left and right. -/
private def index {u : ℕ} (i : Fin u) :=
  if i.val % 2 = 0 then i.val / 2 else u - (i.val / 2 + 1)

private lemma index_lt {u : ℕ} (i : Fin u) : index i < u := by
  unfold index
  split <;> omega

private lemma index_injective {u : ℕ} : Function.Injective (@index u) := by
  intro i j h
  apply Fin.ext
  unfold index at h
  split_ifs at h <;> omega

private lemma index_pair {u : ℕ} (i j : Fin u) (h : i.val + 1 = j.val) :
    index i + index j ≤ u := by
  unfold index
  split_ifs <;> omega

private lemma rank (k : ℕ) : π (Nat.nth Nat.Prime k) = k+1 := by
  exact (Nat.count_succ_eq_succ_count (Nat.prime_nth_prime k)).trans
    (congrArg (· + 1) (Nat.primeCounting'_nth_eq k))

end SharpList

open SharpList

/-- An interval of prime indices just above π(W) can be alternated so
that every product of two neighbors is at most n. The lower bound on
the sum of the prime counts is needed only for primes up to 100√n. -/
theorem sharp_list (A : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (∀ x y : ℕ, n < x*y → (x:ℝ) ≤ 100 * √(n:ℝ) → (y:ℝ) ≤ 100 * √(n:ℝ) →
        2 * (π n.sqrt:ℝ) - (π n.sqrt:ℝ)/(log n)^A ≤ (π x:ℝ) + π y) →
      ∀ W u : ℕ, (W:ℝ)*100 ≤ √(n:ℝ) →
        (u:ℝ) + 2*(π W:ℝ) + 4 + (π n.sqrt:ℝ)/(log n)^A ≤ 2*(π n.sqrt:ℝ) →
        ∃ q : Fin u → ℕ, Function.Injective q ∧ (∀ i, (q i).Prime ∧ W < q i ∧ q i ≤ n) ∧
          (∀ i, q i * W ≤ n) ∧ ∀ i j, i.val+1 = j.val → q i * q j ≤ n := by
  have ht : Tendsto Nat.sqrt atTop atTop := by
    simpa only [Function.comp_def,nat_floor_real_sqrt_eq_nat_sqrt] using
      (tendsto_nat_floor_atTop.comp (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [ht.eventually twice,ht.eventually_ge_atTop 100] with n hn hm hpair W u hw hu
  have hroot : (n.sqrt:ℝ) ≤ √(n:ℝ) := by
    rw [← nat_floor_real_sqrt_eq_nat_sqrt]
    exact Nat.floor_le (sqrt_nonneg _)
  have he : u + π W ≤ 2 * π n.sqrt := by
    have h₀ : 0 ≤ (π n.sqrt:ℝ)/(log n)^A :=
      div_nonneg (by positivity) (pow_nonneg (log_natCast_nonneg _) _)
    exact_mod_cast (show (u:ℝ) + π W ≤ 2*(π n.sqrt:ℝ) by
      linarith only [hu,h₀,Nat.cast_nonneg (α := ℝ) (π W)])
  let q (i : Fin u) := Nat.nth Nat.Prime (π W + index i)
  have hupper (i : Fin u) : q i ≤ 100*n.sqrt := by
    have hi : π W + index i < π (100*n.sqrt) := by
      have := index_lt i
      omega
    exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count hi)
  have hreal (i : Fin u) : (q i:ℝ) ≤ 100 * √(n:ℝ) :=
    (show (q i:ℝ) ≤ 100 * n.sqrt by exact_mod_cast hupper i).trans
      (mul_le_mul_of_nonneg_left hroot (by norm_num))
  refine ⟨q,?_,?_,?_,?_⟩
  · intro i j h
    exact index_injective (Nat.add_left_cancel
      ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h))
  · intro i
    exact ⟨Nat.prime_nth_prime _,
      (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp (Nat.le_add_right (π W) _),
      (hupper i).trans ((Nat.mul_le_mul_right _ hm).trans (Nat.sqrt_le _))⟩
  · intro i
    have hh := mul_le_mul (hreal i) hw (by positivity) (by positivity)
    rw [mul_assoc (100:ℝ),← sq,sq_sqrt (Nat.cast_nonneg _)] at hh
    exact_mod_cast (show (q i:ℝ) * W ≤ n by linarith only [hh])
  · intro i j hij
    by_contra! h
    have hh := hpair (q i) (q j) h (hreal i) (hreal j)
    unfold q at hh
    rw [rank,rank] at hh
    push_cast at hh
    have hi : (index i:ℝ) + index j ≤ u := by exact_mod_cast index_pair i j hij
    linarith only [hh,hu,hi]

end KiwiLean.P16a
