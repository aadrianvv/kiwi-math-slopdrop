import KiwiLean.R199.CrossingData
import KiwiLean.R199.MertensHarmonic

/-!
# R199: transporting a prime mass to a logarithmic interval

A weighted positive part about the lower endpoint is dominated by
the one obtained by filling in all primes in that interval.
The absolute error from the first two Mertens bounds is 32/log y.
-/

namespace KiwiLean.R199.Crossing

open Finset Real Mertens
noncomputable section

def atom (p : ℕ) := 2*(p:ℝ)⁻¹
def coord (y : ℝ) (p : ℕ) := log p / log y

theorem atom_nonneg (p : ℕ) : 0 ≤ atom p := by unfold atom; positivity

theorem sum_atom (P : Finset ℕ) : ∑ p ∈ P, atom p = 2*mass P := by
  rw [mass,mul_sum]; rfl

theorem coord_le {y r : ℝ} (hy : 1 < y) {p : ℕ} (hp : p.Prime) :
    coord y p ≤ r ↔ (p:ℝ) ≤ scale y r := by
  have pp : (0:ℝ) < p := by exact_mod_cast hp.pos
  rw [coord, div_le_iff₀ (log_pos hy),mul_comm r,scale,Real.log_le_iff_le_exp pp]

theorem coord_nonneg {y : ℝ} (hy : 1 < y) {p : ℕ} (hp : p.Prime) :
    0 ≤ coord y p :=
  div_nonneg (log_nonneg (by exact_mod_cast hp.one_le)) (log_pos hy).le

theorem coord_le_one {y : ℝ} (hy : 1 < y) {p : ℕ} (hp : p ∈ Nat.primesLE ⌊y⌋₊) :
    coord y p ≤ 1 := by
  rw [coord_le hy (Nat.prime_of_mem_primesLE hp),scale,mul_one,exp_log (zero_lt_one.trans hy)]
  exact (Nat.le_floor_iff (zero_lt_one.trans hy).le).mp (Nat.le_of_mem_primesLE hp)

private theorem weighted_diff {x z : ℝ} (hx : 0 < x) (hz : x ≤ z) :
    ∑ p ∈ primes x z, log p / p = weighted z - weighted x := by
  have eq : primes x z = Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊x⌋₊ := by
    ext p
    rw [primes,mem_filter,mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE,
      ← Nat.floor_lt hx.le]
    by_cases h : p.Prime <;> simp [h]
  rw [eq,sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.floor_mono hz)),weighted,weighted]

theorem excess_bound {y u v : ℝ} (hy : 1 < y) (hu : 0 < u) (hv : u ≤ v) :
    ∑ p ∈ primes (scale y u) (scale y v), atom p * (coord y p - u) ≤
      2*(v-u) - 2*u*log (v/u) + 32/log y := by
  have ly := log_pos hy
  have h₁ : 1 < scale y u := Real.one_lt_exp_iff.mpr (mul_pos ly hu)
  have h₂ : scale y u ≤ scale y v := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv ly.le)
  have hm := (abs_le.mp (harmonic h₁ h₂)).1
  have lw := (abs_le.mp (weighted_bound h₁.le)).1
  have hw := (abs_le.mp (weighted_bound (h₁.le.trans h₂))).2
  have le (t : ℝ) : log (scale y t) = log y * t := log_exp _
  rw [le,le,mul_div_mul_left _ _ ly.ne'] at hm
  rw [le] at lw hw
  have hs : u * (8 / (log y * u)) = 8/log y := by field_simp
  have hl := mul_le_mul_of_nonneg_left hm hu.le
  rw [mul_neg,hs] at hl
  have eq (p : ℕ) :
      atom p * (coord y p - u) = (2/log y) * (log p / p) - 2*u*(p:ℝ)⁻¹ := by
    unfold atom coord; ring
  simp_rw [eq]
  rw [sum_sub_distrib,← mul_sum,← mul_sum,weighted_diff (zero_lt_one.trans h₁) h₂,← mass]
  have hw' : 2 / log y * (weighted (scale y v)-weighted (scale y u)) ≤
      2*(v-u)+16/log y := by
    field_simp; linarith
  simp only [div_eq_mul_inv] at hl hw' ⊢; linarith

theorem transport {y u v : ℝ} (hy : 1 < y) (hu : 0 < u) (hv : u ≤ v)
    {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime) (cap : ∀ p ∈ P, (p:ℝ) ≤ scale y v) :
    ∑ p ∈ P, atom p * max u (coord y p) ≤
      2 * mass P * u + 2*(v-u) - 2*u*log (v/u) + 32/log y := by
  have step (p : ℕ) (hp : p ∈ P) : atom p * max u (coord y p) =
      atom p*u + if scale y u < (p:ℝ) then atom p * (coord y p - u) else 0 := by
    by_cases h : coord y p ≤ u
    · rw [max_eq_left h,ite_eq_right (not_lt.mpr ((coord_le hy (pr p hp)).mp h)),add_zero]
    · rw [max_eq_right (not_le.mp h).le,ite_eq_left (lt_of_not_ge (mt (coord_le hy (pr p hp)).mpr h))]
      ring
  have sub : P.filter (fun p : ℕ => scale y u < (p:ℝ)) ⊆ primes (scale y u) (scale y v) :=
    fun p hp => let h := mem_filter.mp hp
      mem_primes.mpr ⟨pr p h.1,h.2,cap p h.1⟩
  have up := (sum_le_sum_of_subset_of_nonneg sub (f := fun p => atom p * (coord y p - u))
    (fun p hp _ => mul_nonneg (atom_nonneg p) (sub_nonneg.mpr (le_of_not_ge
      (mt (coord_le hy (mem_primes.mp hp).1).mp (not_le.mpr (mem_primes.mp hp).2.1)))))).trans
        (excess_bound hy hu hv)
  rw [sum_congr rfl step,sum_add_distrib,← sum_mul,sum_atom,← sum_filter]
  linarith

end
end KiwiLean.R199.Crossing
