import KiwiLean.R199.CrossingPairs
import KiwiLean.R199.LateSpectrum
import KiwiLean.R199.SmallPrimeGap

/-!
# R199: first reciprocal-mass crossing and terminal reduction

Find the first prime where the negative-prime mass reaches 1/2.
A terminal estimate at every crossing of a sign with no small negative
primes controls that sign at the original endpoint. Its near-equality
case gives a bound for the mass below the cube root.
-/

namespace KiwiLean.R199.Crossing

open Finset Filter Real
noncomputable section

def Terminal : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ R : ℝ, 1 ≤ R ∧
    ∀ᶠ y : ℝ in atTop, ∀ h : Sign, ∀ v : ℝ, 1 ≤ v →
      mass (h.negPrimes ⌊scale y v⌋₊) ≤ C →
      (∀ p ∈ h.negPrimes ⌊y⌋₊, R ≤ (p:ℝ)) →
      |2*mass (h.negPrimes ⌊y⌋₊) - 1| ≤ 2/y →
        h.avg (scale y v) ≤ hallD-δ ∧
        (h.avg (scale y v) ≤ δ-hallD → tau (h.negPrimes ⌊y⌋₊) y ≤ ε ∧ v ≤ 3*a)

theorem first_crossing {N : ℕ} (h : Sign) (hm : 1 ≤ 2*mass (h.negPrimes N)) :
    ∃ k ∈ h.negPrimes N, |2*mass (h.negPrimes k) - 1| ≤ 2/k := by
  classical
  have hex : ∃ k : ℕ, 1 ≤ 2*mass (h.negPrimes k) := ⟨N,hm⟩
  let k := Nat.find hex
  have kl : k ≤ N := Nat.find_min' hex hm
  have lower : 1 ≤ 2*mass (h.negPrimes k) := Nat.find_spec hex
  have kp : 0 < k := by
    by_contra! hzero
    have hz : h.negPrimes k = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp => ?_
      have p1 := (h.mem_negPrimes.mp hp).1
      have := Nat.le_of_mem_primesLE p1
      have := Nat.two_le_of_mem_primesLE p1
      omega
    rw [hz,mass,sum_empty,mul_zero] at lower
    linarith
  have prev : 2*mass (h.negPrimes (k-1)) < 1 :=
    not_le.mp (Nat.find_min hex (show k-1 < k by omega))
  have sub : ∀ p ∈ h.negPrimes k, p ≠ k → p ∈ h.negPrimes (k-1) := by
    intro p hp ne
    obtain ⟨u,v⟩ := h.mem_negPrimes.mp hp
    have le := Nat.le_of_mem_primesLE u
    exact h.mem_negPrimes.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_of_mem_primesLE u⟩,v⟩
  have hk : k ∈ h.negPrimes k := by
    by_contra out
    have s : h.negPrimes k ⊆ h.negPrimes (k-1) :=
      fun p hp => sub p hp (fun e => out (e ▸ hp))
    linarith [mass_mono s]
  have sub' : h.negPrimes k ⊆ insert k (h.negPrimes (k-1)) :=
    fun p hp => mem_insert.mpr (or_iff_not_imp_left.mpr (sub p hp))
  have out : k ∉ h.negPrimes (k-1) := fun hk =>
    (show ¬ k ≤ k-1 by omega) (Nat.le_of_mem_primesLE (h.mem_negPrimes.mp hk).1)
  have he := mass_mono sub'
  rw [mass,mass,sum_insert out,← mass,← mass] at he
  refine ⟨k,?_,?_⟩
  · obtain ⟨u,v⟩ := h.mem_negPrimes.mp hk
    exact h.mem_negPrimes.mpr ⟨Nat.primesLE_mono kl u,v⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr lower),div_eq_mul_inv]
    linarith

private theorem early_tau {N : ℕ} (h : Sign) {y v : ℝ} (hy : 1 < y)
    (eq : scale y v = N) (hv : v ≤ 3*a) : 2 * mass (h.early N) ≤ tau (h.negPrimes ⌊y⌋₊) y := by
  have ha : scale y a ≤ y := (scale_inc hy a_lt_one.le).trans_eq (scale_one (zero_lt_one.trans hy))
  have sub : h.early N ⊆ initial (h.negPrimes ⌊y⌋₊) (scale y a) := by
    intro p hp
    obtain ⟨mem,le⟩ := mem_filter.mp hp
    obtain ⟨prime,neg⟩ := h.mem_negPrimes.mp mem
    have c : (p:ℝ)^3 ≤ (scale y a)^3 := by
      have pu : (p:ℝ)^3 ≤ N := by exact_mod_cast le
      rw [← eq] at pu
      refine pu.trans ((scale_inc hy hv).trans_eq ?_)
      rw [scale,scale,← Real.exp_nat_mul]
      norm_num
      ring_nf
    have b : (p:ℝ) ≤ scale y a := le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (scale_pos _ _).le c
    exact mem_filter.mpr ⟨h.mem_negPrimes.mpr ⟨Nat.mem_primesLE.mpr
      ⟨Nat.le_floor (b.trans ha),Nat.prime_of_mem_primesLE prime⟩,neg⟩,b⟩
  exact mul_le_mul_of_nonneg_left (mass_mono sub) (by norm_num)

theorem Terminal.crossed (H : Terminal) {C ε : ℝ} (hc : 1 ≤ C) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ R : ℝ, 1 ≤ R ∧ ∀ N : ℕ, ∀ h : Sign,
      mass (h.negPrimes N) ≤ C →
      (∀ p ∈ h.negPrimes N, R ≤ (p:ℝ)) → 1 ≤ 2*mass (h.negPrimes N) →
      h.mean N ≤ hallD-δ ∧ (h.mean N ≤ δ-hallD → 2*mass (h.early N) ≤ ε) := by
  obtain ⟨δ,dp,r,rp,H⟩ := H C hc ε he
  obtain ⟨Y,big⟩ := eventually_atTop.mp H
  refine ⟨δ,dp,max r Y,rp.trans (le_max_left _ _),?_⟩
  intro N h m start large
  obtain ⟨k,mem,hit⟩ := first_crossing h large
  have small := (h.mem_negPrimes.mp mem).1
  have kn := Nat.le_of_mem_primesLE small
  have kp : (1:ℝ) < k := by exact_mod_cast (Nat.two_le_of_mem_primesLE small)
  have kp' := zero_lt_one.trans kp
  have kn' : (k:ℝ) ≤ N := Nat.cast_le.mpr kn
  let v := log N / log k
  have eq : scale k v = N := by
    rw [scale,show v = log N / log k from rfl,mul_div_cancel₀ _ (log_pos kp).ne',exp_log (kp'.trans_le kn')]
  have one : 1 ≤ v := (one_le_div (log_pos kp)).mpr (log_le_log kp' kn')
  have sub : h.negPrimes k ⊆ h.negPrimes N :=
    filter_subset_filter _ (Nat.primesLE_mono kn)
  have starts (p : ℕ) (hp : p ∈ h.negPrimes k) : r ≤ p :=
    (le_max_left _ Y).trans (start p (sub hp))
  have est := big k ((le_max_right r _).trans (start k mem)) h v one
  rw [eq,Sign.avg_nat,Nat.floor_natCast,Nat.floor_natCast] at est
  obtain ⟨hi,lo⟩ := est m starts hit
  exact ⟨hi,fun close => (early_tau h kp eq (lo close).2).trans (by simpa only [Nat.floor_natCast] using (lo close).1)⟩

end
end KiwiLean.R199.Crossing
