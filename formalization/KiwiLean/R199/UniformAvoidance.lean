import KiwiLean.R199.SieveLocal
import KiwiLean.R199.SieveLift

/-!
# R199 §7: uniform avoidance under a bounded reciprocal-mass constraint

Every prime set of reciprocal mass at most C misses a positive
proportion of the integers in the initial interval. The proportion
and the threshold depend on C alone. The proof uses a recursive
finite sieve, a light logarithmic band, elementary Chebyshev windows,
and a one-prime second-moment lifting argument.
-/

namespace KiwiLean.R199

open Finset Filter Real Sieve

private theorem scale_range {U L J N j : ℕ} (u : 1 ≤ U)
    (n : 0 < N) (js : 1 ≤ J) (e : J = Nat.log 3 N / (4*U*U^L))
    (lo : J ≤ j) (hi : j ≤ U^L*J) :
    (3:ℝ)^(4*(U*j)) ≤ N ∧ (N:ℝ) ≤ 3^((8+2*(4*U*U^L))*(U*j)) := by
  let D := 4*U*U^L
  have up : 0 < U := u
  have dp : 0 < D := by unfold D; positivity
  have le : 4*(U*j) ≤ Nat.log 3 N := calc
    _ ≤ 4*(U*(U^L*J)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left U hi)
    _ = J*D := by unfold D; ring
    _ ≤ _ := by rw [e]; exact Nat.div_mul_le_self _ _
  have lt : Nat.log 3 N < (8+2*D)*(U*j) := calc
    _ < (J+1)*D := (Nat.div_lt_iff_lt_mul dp).mp (by rw [← e]; omega)
    _ ≤ (2*(U*j))*D := Nat.mul_le_mul_right D
      (by have := Nat.le_mul_of_pos_left j up; omega)
    _ ≤ _ := by nlinarith
  constructor
  · exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 3) le).trans
      (Nat.pow_log_le_self _ n.ne')
  · exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 3) N).le.trans
      (Nat.pow_le_pow_right (by decide : 0 < 3) lt)

theorem uniform_avoidance (C : ℝ) (_one : 1 ≤ C) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ N : ℕ in atTop, ∀ P ⊆ Nat.primesLE N, mass P ≤ C →
      κ * N ≤ (((segment N) \ hit P N).card : ℝ) := by
  let ρ := exp (-(2*C))
  have rp : 0 < ρ := exp_pos _
  let δ : ℝ := min (ρ/8) (1/14400)
  have dp : 0 < δ := by unfold δ; positivity
  obtain ⟨r,hr⟩ := ((FloorSemiring.tendsto_pow_div_factorial_atTop C).eventually_lt_const
    (show (0:ℝ) < ρ/8 by positivity)).exists
  let U := 8+8*r
  have u : 8 ≤ U := by unfold U; omega
  have up : 0 < U := by omega
  obtain ⟨L,hL⟩ := exists_nat_gt (C/δ)
  have hg := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 3)
  obtain ⟨M,hm⟩ := eventually_atTop.mp
    ((rich.and (hg.eventually (eventually_ge_atTop (8/ρ)))).and (eventually_ge_atTop 1))
  let D := 4*U*U^L
  have hdpos : 0 < D := by unfold D; positivity
  have hd : 0 < ρ/2 := by positivity
  refine ⟨lifted (ρ/2) (2*D),lifted_pos hd _,?_⟩
  filter_upwards [eventually_ge_atTop (3^(M*D)),eventually_gt_atTop 0] with N hN hn P hp massP
  let J := Nat.log 3 N / D
  have hJ : M ≤ J := (Nat.le_div_iff_mul_le hdpos).mpr
    (Nat.le_log_of_pow_le (by decide : 1 < 3) hN)
  have hlight : mass (base P (U^L*J)) < L*δ :=
    ((mass_mono (filter_subset _ _)).trans massP).trans_lt ((div_lt_iff₀ dp).mp hL)
  obtain ⟨j,lo,hi,hb⟩ := light up P hlight
  have jk := Nat.le_mul_of_pos_left j up
  have js := (hm J hJ).2
  obtain ⟨⟨hw,hgk⟩,_⟩ := hm (U*j) (hJ.trans (lo.trans jk))
  obtain ⟨W,hw₁,hw₂⟩ := hw u rfl (hb.le.trans (min_le_right _ _))
  have hbig := hgk.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3)
    (show U*j ≤ 2*(U*j) by omega))
  have primes (p : ℕ) (h : p ∈ P) := Nat.prime_of_mem_primesLE (hp h)
  obtain ⟨nlo,nhi⟩ := scale_range up hn js rfl lo hi
  have local_bound (X : ℝ) := local_lower (X := X) primes massP rp le_rfl hr.le
    (U := U) le_rfl (js.trans lo) (hb.le.trans (min_le_left _ _)) hbig
  rw [← survivors_eq]
  exact Sieve.extend hd primes hw₁ hw₂ local_bound (2*D) N nlo nhi

end KiwiLean.R199
