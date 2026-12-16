import KiwiLean.R199.SignMajor
import KiwiLean.R199.MertensFirst

/-!
# R199: logarithmic weights and a divisor sum over prime powers

Uniform constants suffice: Chebyshev gives ψ(X) ≤ 7X. The reciprocal
sum of the von Mangoldt function differs from log X by at most 7.
-/

namespace KiwiLean.R199

open Finset Real
open ArithmeticFunction (vonMangoldt_sum vonMangoldt_pos_iff vonMangoldt_nonneg vonMangoldt_apply_prime)
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

def mangoldtMass (X : ℝ) := ∑ m ∈ segment ⌊X⌋₊, Λ m / (m:ℝ)

theorem psi_bound {X : ℝ} (hx : 0 ≤ X) :
    ∑ d ∈ segment ⌊X⌋₊, Λ d ≤ 7*X := by
  rw [segment,show (1:ℕ) = 0+1 by rfl,Icc_add_one_left_eq_Ioc]
  exact (Chebyshev.psi_le_const_mul_self hx).trans
    (mul_le_mul_of_nonneg_right (by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]) hx)

theorem divisor_log_sum (X : ℝ) :
    ∑ d ∈ segment ⌊X⌋₊, Λ d * ⌊X/d⌋₊ = ∑ n ∈ segment ⌊X⌋₊, log n := by
  have he := divisor_pairs X (fun d _ => Λ d)
  simp only [vonMangoldt_sum,sum_const,nsmul_eq_mul,card_segment] at he
  exact (sum_congr rfl fun _ _ => mul_comm _ _).trans he.symm

theorem mangoldtMass_bound {X : ℝ} (hx : 1 ≤ X) :
    log X - 4 ≤ mangoldtMass X ∧ mangoldtMass X ≤ log X + 7 := by
  have xp := zero_lt_one.trans_le hx
  constructor
  · have sub : Nat.primesLE ⌊X⌋₊ ⊆ segment ⌊X⌋₊ := by
      intro p hp
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).pos,Nat.le_of_mem_primesLE hp⟩
    have est := (abs_le.mp (Mertens.weighted_bound hx)).1
    apply le_trans (show log X - 4 ≤ Mertens.weighted X by linarith)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (f := fun m => Λ m / (m:ℝ))
      (fun _ _ _ => div_nonneg vonMangoldt_nonneg (by positivity)))
    exact le_of_eq (sum_congr rfl fun p hp => by
      rw [vonMangoldt_apply_prime (Nat.prime_of_mem_primesLE hp)])
  · have h (d : ℕ) (_hd : d ∈ segment ⌊X⌋₊) :
        X*(Λ d / d) ≤ Λ d * ⌊X/d⌋₊ + Λ d := by
      have hh := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (X/d)).le
        (vonMangoldt_nonneg (n := d))
      rw [mul_div_assoc' X (Λ d),mul_comm X, mul_div_assoc]
      linarith
    have hg := sum_le_sum h
    rw [← mul_sum,sum_add_distrib,divisor_log_sum] at hg
    have filt : ∑ n ∈ segment ⌊X⌋₊, log n ≤ X*log X := by
      have term (n : ℕ) (hn : n ∈ segment ⌊X⌋₊) : log n ≤ log X := by
        obtain ⟨lo,hi⟩ := mem_Icc.mp hn
        exact log_le_log (by exact_mod_cast (show 0 < n from lo)) ((Nat.cast_le.mpr hi).trans
          (Nat.floor_le xp.le))
      refine (sum_le_sum term).trans ?_
      rw [sum_const,nsmul_eq_mul,card_segment]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le xp.le) (log_nonneg hx)
    apply le_of_mul_le_mul_left _ xp
    unfold mangoldtMass
    linarith [psi_bound xp.le]

theorem mangoldtMass_nonneg (X : ℝ) : 0 ≤ mangoldtMass X :=
  sum_nonneg (fun _ _ => div_nonneg vonMangoldt_nonneg (by positivity))

theorem mangoldtMass_strip {X Y : ℝ} (hy : 0 < Y) (hle : Y ≤ X) (hx : 1 ≤ X) :
    (∑ m ∈ segment ⌊X⌋₊, if Y < (m:ℝ) then Λ m / (m:ℝ) else 0) ≤ log (X/Y) + 11 := by
  have sub : segment ⌊Y⌋₊ ⊆ segment ⌊X⌋₊ := Icc_subset_Icc_right (Nat.floor_mono hle)
  have he : (segment ⌊X⌋₊).filter (fun m : ℕ => Y < (m:ℝ)) =
      segment ⌊X⌋₊ \ segment ⌊Y⌋₊ := by
    ext m
    rw [mem_filter,mem_sdiff,segment,segment,mem_Icc,mem_Icc,← Nat.floor_lt hy.le]
    omega
  rw [← sum_filter,he,sum_sdiff_eq_sub sub,Real.log_div (hy.trans_le hle).ne' hy.ne']
  change mangoldtMass X - mangoldtMass Y ≤ _
  have low : log Y - 4 ≤ mangoldtMass Y := by
    rcases le_total 1 Y with h|h
    · exact (mangoldtMass_bound h).1
    · linarith [log_nonpos hy.le h,mangoldtMass_nonneg Y]
  linarith [(mangoldtMass_bound hx).2]

namespace Sign

variable (h : Sign)

theorem major_mul {a m : ℕ} (ha : 0 < a) (hm : 0 < m) :
    h.major (a*m) * Λ m ≤ 2*h.major a * Λ m := by
  rcases (vonMangoldt_nonneg (n := m)).eq_or_lt with he|hl
  · rw [← he,mul_zero,mul_zero]
  apply mul_le_mul_of_nonneg_right _ hl.le
  obtain ⟨p,k,hp,hk,he⟩ := (isPrimePow_nat_iff m).mp (vonMangoldt_pos_iff.mp hl)
  have hmf : m.primeFactors = {p} := he ▸ Nat.primeFactors_prime_pow hk.ne' hp
  have hs : (a*m).primeFactors = insert p a.primeFactors := by
    rw [Nat.primeFactors_mul ha.ne' hm.ne',hmf,union_comm,singleton_union]
  by_cases hf : p ∈ a.primeFactors
  · rw [show h.major (a*m) = h.major a by simp only [major,hs,insert_eq_of_mem hf]]
    linarith [h.major_nonneg a]
  · have e : h.major (a*m) = (1-h.value p)*h.major a := by
      rw [major,hs,prod_insert hf]; rfl
    rw [e]
    exact mul_le_mul_of_nonneg_right (by rcases h.unit p with e|e <;> linarith)
      (h.major_nonneg _)

theorem major_log_sum {X : ℝ} (w : ℕ → ℝ) (hw : ∀ n : ℕ, 0 ≤ w n) :
    (∑ n ∈ segment ⌊X⌋₊, h.major n * log n * w n) ≤
      ∑ a ∈ segment ⌊X⌋₊, 2*h.major a * ∑ m ∈ segment ⌊X/a⌋₊, Λ m * w (a*m) := by
  have e := divisor_pairs X (fun a n => h.major n * Λ (n/a) * w n)
  have he (n : ℕ) : (∑ a ∈ n.divisors, h.major n * Λ (n/a) * w n) =
      h.major n * log n * w n := by
    rw [← sum_mul,← mul_sum,Nat.sum_div_divisors,vonMangoldt_sum]
  simp_rw [he] at e
  rw [e]
  apply sum_le_sum
  intro a ha
  have ap : 0 < a := (mem_Icc.mp ha).1
  rw [mul_sum]
  apply sum_le_sum
  intro m hm
  rw [Nat.mul_div_cancel_left _ ap,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.major_mul ap (mem_Icc.mp hm).1) (hw _)

end Sign
end
end KiwiLean.R199
