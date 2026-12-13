module

public import KiwiLean.P16a.QuantileOneFinite

/-! The dense quantile bound when each integer has at most one large
prime factor. The small-prime supports alone suffice as labels, regardless
of multiplicities. -/
@[expose] public section
namespace KiwiLean.P16a
open Finset Real Filter
open scoped Nat.Prime

namespace QuantileOne

/-- Two small supports and the target number of repetitions cost
substantially less than the excess above the prime count. -/
private theorem room {C D : ℝ} (_hC : 0 < C) (_hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, let J := log (log n)
      exp (J^7)^2 * (C*J) < (n:ℝ) / (4*(log n)^D) := by
  have hL := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hJ := tendsto_log_atTop.comp hL
  have hsmall := (isLittleO_pow_exp_atTop (n := 7)).bound (show 0 < (1:ℝ)/20 by norm_num)
  filter_upwards [eventually_gt_atTop 0, hL.eventually_gt_atTop 0,
    hJ.eventually_ge_atTop 1, hJ.eventually_ge_atTop C, hJ.eventually_ge_atTop D,
    hJ.eventually hsmall] with n hn hl hj hc hd hh
  intro J
  change 0 < log n at hl
  change 1 ≤ J at hj
  change C ≤ J at hc
  change D ≤ J at hd
  change ‖J^7‖ ≤ 1/20 * ‖exp J‖ at hh
  have hj' : 0 < J := zero_lt_one.trans_le hj
  have he : exp J = log n := exp_log hl
  rw [norm_eq_abs,norm_eq_abs,abs_of_pos (by positivity),abs_of_pos (exp_pos J),he] at hh
  have h₁ : C*J ≤ J^7 := (mul_le_mul_of_nonneg_right hc hj'.le).trans
    (by rw [← sq]; exact pow_le_pow_right₀ hj (by decide))
  have h₂ : J*D ≤ J^7 := (mul_le_mul_of_nonneg_left hd hj'.le).trans
    (by rw [← sq]; exact pow_le_pow_right₀ hj (by decide))
  rw [lt_div_iff₀ (by positivity)]
  calc
    _ ≤ exp (J^7)^2 * exp (C*J) * (exp 4 * (log n)^D) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (C*J)])
        (by positivity)) (mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 4])
          (by positivity)) (by positivity) (by positivity)
    _ = exp (J^7 + J^7 + C*J + (4 + J*D)) := by
      rw [rpow_def_of_pos hl, sq, ← exp_add, ← exp_add, ← exp_add, ← exp_add]
    _ < n := (exp_lt_exp.mpr (show _ < log n by
      linarith only [hh,h₁,h₂,one_le_pow₀ hj (n := 7)])).trans_eq
        (exp_log (Nat.cast_pos.mpr hn))

private lemma label {x n : ℕ} {X : ℝ} (hn : 2 ≤ n) (hx : x ≤ n)
    (h : (x.primeFactors.filter (fun p : ℕ => X < (p:ℝ))).card ≤ 1) :
    ∃ p ∈ Nat.primesLE n,
      x.primeFactors ⊆ insert p (x.primeFactors.filter fun q : ℕ => (q:ℝ) ≤ X) := by
  rcases (x.primeFactors.filter (fun p : ℕ => X < (p:ℝ))).eq_empty_or_nonempty with hem | ⟨p,hp⟩
  · refine ⟨2,Nat.mem_primesLE.mpr ⟨hn,Nat.prime_two⟩,fun q hq => mem_insert_of_mem ?_⟩
    exact mem_filter.mpr ⟨hq, le_of_not_gt fun h' =>
      notMem_empty q (hem ▸ mem_filter.mpr ⟨hq,h'⟩)⟩
  have hp' := (mem_filter.mp hp).1
  refine ⟨p,Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp').trans hx,
    Nat.prime_of_mem_primeFactors hp'⟩,fun q hq => ?_⟩
  rcases le_or_gt (q:ℝ) X with hq' | hq'
  · exact mem_insert_of_mem (mem_filter.mpr ⟨hq,hq'⟩)
  · exact mem_insert.mpr (.inl (card_le_one.mp h _ (mem_filter.mpr ⟨hq,hq'⟩) _ hp))

end QuantileOne

/-- In a dense family with at most one large prime per member, R primes
suffice for more than R members. A member with no large prime can be
assigned the default prime two. -/
theorem quantile_one {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ R : ℕ, log (log n)/2 ≤ (R:ℝ) → (R:ℝ) ≤ C*log (log n) →
      ∀ A ⊆ Icc 1 n, (π n:ℝ) + n/(4*(log n)^D) ≤ (A.card:ℝ) →
      (∀ x ∈ A, good n x ∧
        (x.primeFactors.filter (fun p : ℕ => exp ((log (log n))^6) < (p:ℝ))).card ≤ 1) →
      ∃ P : Finset ℕ, P.card ≤ R ∧ (∀ p ∈ P, p.Prime) ∧
        R < #{x ∈ A | x.primeFactors ⊆ P} := by
  have hL := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 2, (tendsto_log_atTop.comp hL).eventually_ge_atTop 10,
    QuantileOne.room hC hD] with n hn hj hroom R hlo hhi A hA hcard hgood
  let J := log (log n)
  let S (x : ℕ) := x.primeFactors.filter (fun z : ℕ => (z:ℝ) ≤ exp (J^6))
  change 10 ≤ J at hj
  have hj' : 0 < J := by linarith
  have hsize (x : ℕ) (hx : x ∈ A) : ((S x).card:ℝ) < J/100 := (hgood x hx).1
  have hprime (x : ℕ) (_ : x ∈ A) (z : ℕ) (hz : z ∈ S x) : z.Prime :=
    Nat.prime_of_mem_primeFactors (mem_filter.mp hz).1
  have hlabel (x : ℕ) (hx : x ∈ A) :
      ∃ p ∈ Nat.primesLE n, x.primeFactors ⊆ insert p (S x) :=
    QuantileOne.label hn (mem_Icc.mp (hA hx)).2 (hgood x hx).2
  choose! p hp hc using hlabel
  refine QuantileOne.finite p S hp hprime hc ?_ ?_
  · intro x hx
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    linarith only [hsize x hx,hj,hlo]
  have hprod (x : ℕ) (hx : x ∈ A) : ∏ z ∈ S x, z ≤ ⌊exp (J^7)⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_prod]
    refine le_trans (b := ∏ _z ∈ S x, exp (J^6))
      (prod_le_prod₀ (fun _ _ => by positivity) (fun z hz => (mem_filter.mp hz).2)) ?_
    rw [prod_const, ← exp_nat_mul, exp_le_exp, pow_succ' J 6]
    exact mul_le_mul_of_nonneg_right (by linarith only [hj,hsize x hx]) (by positivity)
  have hc' : ((A.image S).card:ℝ) ≤ exp (J^7) :=
    (Nat.cast_le.mpr (QuantileOne.support_count hprime hprod)).trans (Nat.floor_le (by positivity))
  apply (Nat.cast_lt (α := ℝ)).mp
  push_cast
  exact lt_of_lt_of_le (add_lt_add_right
    (lt_of_le_of_lt (mul_le_mul (pow_le_pow_left₀ (by positivity) hc' 2) hhi
      (by positivity) (by positivity)) hroom) _) hcard

end KiwiLean.P16a
