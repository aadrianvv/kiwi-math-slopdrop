import KiwiLean.R199.CrossingSelection
import KiwiLean.R199.SmallPrimeSuppression
import KiwiLean.R199.SingleHit

/-!
# R199: removal of a fixed initial interval of primes

The Euler factor tracks the discarded mass. A sign whose remaining
mass is below the first crossing is harmless at either endpoint:
use the two-term sieve polynomial and the cost of the Euler factor.
-/

namespace KiwiLean.R199.Crossing

open Finset Filter Real GSProfile
noncomputable section

theorem clean (C : ℝ) {R η : ℝ} (hr : 1 ≤ R) (he : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ h : Sign, mass (h.negPrimes N) ≤ C →
      ∃ (k : Sign) (p e : ℝ), 0 ≤ p ∧ 0 ≤ e ∧ e ≤ 1 ∧ e*(1+2*p) ≤ 1 ∧
        |h.mean N-e*k.mean N| ≤ η ∧ mass (k.negPrimes N) + p = mass (h.negPrimes N) ∧
        mass (h.early N) ≤ mass (k.early N) + p ∧ (∀ q ∈ k.negPrimes N, R ≤ (q:ℝ)) := by
  let B := 2*exp (4*C)*(68*C+4*(log R+4))
  have grow : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [grow.eventually (eventually_ge_atTop (B/η)),eventually_gt_atTop 1]
    with N big hn h m
  let P := initial (h.negPrimes N) R
  let k := h.toggle P
  have sub : P ⊆ h.negPrimes N := filter_subset _ _
  have pr (p : ℕ) (hp : p ∈ P) : 2 ≤ p := Nat.two_le_of_mem_primesLE (mem_filter.mp (sub hp)).1
  have ep := euler_nonneg pr
  have eu := euler_bound pr
  have mp := mass_nonneg P
  refine ⟨k,mass P,euler P,mp,ep,by nlinarith,eu,?_,?_,?_,?_⟩
  · have one : (1:ℝ) < N := by exact_mod_cast hn
    have d := h.suppress (C := C) (P := P) one.le hr (by rw [Nat.floor_natCast];exact m)
      (by rw [Nat.floor_natCast];exact sub) (fun p hp => (mem_filter.mp hp).2)
    rw [Sign.avg_nat,Sign.avg_nat] at d
    exact le_of_mul_le_mul_right (d.trans (by linarith [(div_le_iff₀ he).mp big])) (log_pos one)
  · rw [show k.negPrimes N = _ from h.toggle_negPrimes sub,mass,mass,mass,sum_sdiff sub]
  · have cost : h.early N \ P ⊆ k.early N := by
      rw [Sign.early,Sign.early,show k.negPrimes N = _ from h.toggle_negPrimes sub]
      intro q hq
      obtain ⟨a,b⟩ := mem_sdiff.mp hq
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp a).1,b⟩,(mem_filter.mp a).2⟩
    have t : mass (h.early N \ P) + mass (h.early N ∩ P) = mass (h.early N) := by
      unfold mass; rw [← sum_union (disjoint_sdiff_inter _ _),sdiff_union_inter]
    linarith [mass_mono cost,mass_mono (inter_subset_right (s₁ := h.early N) (s₂ := P))]
  · rw [show k.negPrimes N = _ from h.toggle_negPrimes sub]
    intro q hq
    obtain ⟨a,b⟩ := mem_sdiff.mp hq
    exact le_of_not_ge (fun h => b (mem_filter.mpr ⟨a,h⟩))

private theorem unmarked {N : ℕ} (h : Sign) (hn : 0 < N) :
    1-2*mass (h.negPrimes N)-1/N ≤ h.mean N ∧
    h.mean N ≤ 1-2*mass (h.negPrimes N)+(2*mass (h.negPrimes N))^2/2 +
      2*((Nat.primesLE N).card : ℝ)/N := by
  let P := h.negPrimes N
  have pr (p : ℕ) (hp : p ∈ P) := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  have full : initial P N = P := filter_true_of_mem fun p hp =>
    Nat.cast_le.mpr (Nat.le_of_mem_primesLE (mem_filter.mp hp).1)
  have he : h.avg N = (Sign.mark P).avg N := by
    unfold Sign.avg
    rw [Nat.floor_natCast]
    congr 1
    refine sum_congr rfl fun n hmem => ?_
    have s := same_below h N (mem_Icc.mp hmem).1 (Nat.cast_le.mpr (mem_Icc.mp hmem).2)
    rwa [Nat.floor_natCast] at s
  have b := basic pr (show (0:ℝ) < N by positivity)
  rw [← he,Sign.avg_nat,I₁,full,Nat.floor_natCast] at b
  exact ⟨b.1,by linarith [b.2,I₂_cap pr N]⟩

private theorem quadratic {x p : ℝ} (hp : 0 ≤ p) (hx : x ≤ 1)
    (hx' : 0 ≤ x) (h : 2/3 ≤ p+x) :
    1-x+x^2/2 ≤ 3/5*(1+p) := by
  rcases le_total x (2/3) with lo|hi
  · nlinarith [mul_nonneg hx' (sub_nonneg.mpr lo)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hx)]

theorem no_hit :
    ∀ᶠ N : ℕ in atTop, ∀ k : Sign, 2*mass (k.negPrimes N) ≤ 1 →
      -(1/100) ≤ k.mean N ∧
        ∀ p e : ℝ, 0 ≤ p → 0 ≤ e → e ≤ 1 → e*(1+2*p) ≤ 1 →
        1/3 ≤ mass (k.negPrimes N) + p → e*k.mean N ≤ 61/100 := by
  filter_upwards [eventually_few_primes (show (0:ℝ) < 1/200 by norm_num),
    eventually_ge_atTop 100] with N few hn k m
  have np : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ip : 1/(N:ℝ) ≤ 1/100 := (div_le_div_of_nonneg_left zero_le_one (by norm_num)
    (by exact_mod_cast hn))
  have ic : 2*((Nat.primesLE N).card:ℝ)/N ≤ 1/100 := (div_le_iff₀ np).mpr (by linarith)
  obtain ⟨lo,up⟩ := unmarked k (by omega : 0 < N)
  refine ⟨by linarith,?_⟩
  intro p e hp he eu cost high
  have q := quadratic (p := 2*p) (by positivity) m
    (by linarith [mass_nonneg (k.negPrimes N)]) (by linarith)
  have t : k.mean N ≤ 3/5*(1+2*p)+1/100 := by linarith
  linarith [mul_le_mul_of_nonneg_left t he]

end
end KiwiLean.R199.Crossing
