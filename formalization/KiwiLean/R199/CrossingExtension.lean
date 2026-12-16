import KiwiLean.R199.ThirdBound
import KiwiLean.R199.SignDiscrepancy
import KiwiLean.R199.MertensHarmonic

/-!
# From the crossing scale to its square

There can be at most one negative prime above y in an integer
up to y², including multiplicity. We retain the exact average on
the smaller residual interval and bound it by the first moment.
-/

namespace KiwiLean.R199.Crossing

open Finset Filter Real Mertens
noncomputable section

def outside (h : Sign) (y X : ℝ) :=
  (h.negPrimes ⌊X⌋₊).filter fun p : ℕ => y < p

theorem mem_outside {h : Sign} {y X : ℝ} {p : ℕ} :
    p ∈ outside h y X ↔ p ∈ primes y X ∧ h.value p = -1 := by
  rw [outside, mem_filter, Sign.mem_negPrimes, primes, mem_filter]
  tauto

theorem same_below (h : Sign) (y : ℝ) {n : ℕ} (pos : 0 < n) (le : (n:ℝ) ≤ y) :
    h.value n = (Sign.mark (h.negPrimes ⌊y⌋₊)).value n := by
  apply Sign.agree_of_prime_agreement _ _ pos
  intro p pr d
  have mem : p ∈ Nat.primesLE ⌊y⌋₊ :=
    Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd pos d).trans (Nat.le_floor le),pr⟩
  rw [Sign.mark_prime _ pr]
  split
  · rename_i h
    exact (mem_filter.mp h).2
  · rename_i no
    exact (h.unit p).resolve_right (fun e => no (mem_filter.mpr ⟨mem,e⟩))

private theorem residual {p : ℕ} {y X : ℝ} (yp : 0 < y)
    (bound : X ≤ y*y) (yp' : y < p) : X / p ≤ y :=
  (div_le_iff₀ (yp.trans yp')).mpr (bound.trans (mul_le_mul_of_nonneg_left yp'.le yp.le))

private theorem correction (h : Sign) {y X : ℝ} (yp : 0 < y)
    (bound : X ≤ y*y) {n : ℕ} (hn : n ∈ segment ⌊X⌋₊) :
    let k := Sign.mark (h.negPrimes ⌊y⌋₊)
    k.value n - h.value n = 2*∑ p ∈ outside h y X, if p ∣ n then k.value n else 0 := by
  intro k
  obtain ⟨pos, le⟩ := mem_Icc.mp hn
  by_cases mark : ∃ p ∈ outside h y X, p ∣ n
  · obtain ⟨p,hp,d⟩ := mark
    obtain ⟨prime, neg⟩ := mem_outside.mp hp
    obtain ⟨pr, large, up⟩ := mem_primes.mp prime
    have short := residual yp bound large
    have pp := Nat.le_of_dvd pos d
    have clean : p ∉ h.negPrimes ⌊y⌋₊ := fun he => large.not_ge
      ((Nat.le_floor_iff' pr.ne_zero).mp (Nat.le_of_mem_primesLE (mem_filter.mp he).1))
    have label : k.value p = 1 := by
      unfold k
      rw [Sign.mark_prime _ pr,ite_eq_right clean]
    have room : (↑(n / p) : ℝ) ≤ y :=
      (Nat.cast_div_le.trans (div_le_div_of_nonneg_right
        ((Nat.cast_le.mpr le).trans (Nat.floor_le ((yp.trans large).le.trans up)))
        (Nat.cast_nonneg p))).trans short
    have mp := Nat.div_pos pp pr.pos
    have he := h.mul p (n/p) pr.ne_zero mp.ne'
    have ke := k.mul p (n/p) pr.ne_zero mp.ne'
    rw [Nat.mul_div_cancel' d,neg,same_below h y mp room] at he
    rw [Nat.mul_div_cancel' d,label] at ke
    rw [sum_eq_single_of_mem p hp,ite_eq_left d]
    · unfold k at *
      linarith
    intro q hq qne
    refine ite_eq_right ?_
    intro div
    obtain ⟨qr, big, _⟩ := mem_primes.mp (mem_outside.mp hq).1
    have pq := ((Nat.coprime_primes pr qr).mpr (Ne.symm qne)).mul_dvd_of_dvd_of_dvd d div
    have qr' := (Nat.mul_dvd_mul_iff_left pr.pos).mp
      (show p*q ∣ p*(n/p) by rwa [Nat.mul_div_cancel' d])
    exact big.not_ge ((Nat.cast_le.mpr (Nat.le_of_dvd mp qr')).trans room)
  · push Not at mark
    have eq : h.value n = k.value n := by
      apply Sign.agree_of_prime_agreement _ _ pos
      intro p pr div
      unfold k
      rw [Sign.mark_prime _ pr]
      split
      · rename_i mem
        exact (mem_filter.mp mem).2
      · rename_i no
        apply (h.unit p).resolve_right
        intro neg
        have high : y < p := lt_of_not_ge (fun e => no (mem_filter.mpr
          ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor e,pr⟩,neg⟩))
        exact mark p (mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr
          ⟨(Nat.le_of_dvd pos div).trans le,pr⟩,neg⟩,high⟩) div
    rw [eq,sub_self,sum_eq_zero (fun p hp => ite_eq_right (mark p hp)),mul_zero]

theorem extend (h : Sign) {y X : ℝ} (yp : 0 < y) (xp : 0 < X)
    (bound : X ≤ y*y) :
    let k := Sign.mark (h.negPrimes ⌊y⌋₊)
    k.avg X - h.avg X = 2*∑ p ∈ outside h y X, (p:ℝ)⁻¹ * k.avg (X/p) := by
  intro k
  unfold Sign.avg
  rw [← sub_div, ← sum_sub_distrib]
  have point (n : ℕ) (hn : n ∈ segment ⌊X⌋₊) :
      k.value n - h.value n = 2*∑ p ∈ outside h y X, if p ∣ n then k.value n else 0 :=
    correction h yp bound hn
  rw [sum_congr rfl point, ← mul_sum, sum_comm, mul_div_assoc, sum_div]
  congr 1
  apply sum_congr rfl
  intro p hp
  obtain ⟨pr, large, _⟩ := mem_primes.mp (mem_outside.mp hp).1
  have clean : p ∉ h.negPrimes ⌊y⌋₊ := fun he => large.not_ge
    ((Nat.le_floor_iff' pr.ne_zero).mp (Nat.le_of_mem_primesLE (mem_filter.mp he).1))
  have label : k.value p = 1 := by
    unfold k
    rw [Sign.mark_prime _ pr,ite_eq_right clean]
  rw [← sum_filter]
  change (∑ n ∈ multiples (segment ⌊X⌋₊) p, k.value n) / X = _
  rw [segment_mul_sum X pr.pos]
  have prod (m : ℕ) (hm : m ∈ segment ⌊X/p⌋₊) : k.value (p*m) = k.value m := by
    rw [k.mul _ _ pr.ne_zero (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hm).1),label,one_mul]
  rw [sum_congr rfl prod]
  have pp := yp.trans large
  field_simp

end
end KiwiLean.R199.Crossing
