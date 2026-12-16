import KiwiLean.R199.SignKernel

/-!
# R199: reciprocal mass of the signed divisor kernel

The absolute Möbius transform is supported on integers composed of
negative primes, with weight two per distinct prime. Removing one
allowed prime gives the local upper factor (p+1)/(p−1). No infinite
product or limiting interchange is necessary.
-/

namespace KiwiLean.R199.Sign

open Finset Real
noncomputable section

private def supported (P : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, if p ∈ P then (2:ℝ) else 0

private theorem supported_nonneg (P : Finset ℕ) (n : ℕ) : 0 ≤ supported P n := by
  apply prod_nonneg
  intro p _
  split <;> norm_num

private theorem supported_zero {P : Finset ℕ} {n p : ℕ} (hp : p ∈ n.primeFactors)
    (out : p ∉ P) : supported P n = 0 := prod_eq_zero hp (ite_eq_right out)

private theorem supported_same {P : Finset ℕ} {n p : ℕ} (out : p ∉ n.primeFactors) :
    supported (insert p P) n = supported P n := by
  apply prod_congr rfl
  intro q hq
  have ne : q ≠ p := fun e => out (e ▸ hq)
  simp [ne]

private theorem supported_mul {P : Finset ℕ} {m p : ℕ} (hm : 0 < m)
    (hp : p.Prime) (out : p ∉ P) :
    supported (insert p P) (p*m) =
      supported P (p*m) + (supported (insert p P) m + supported P m) := by
  have he : (p*m).primeFactors = insert p m.primeFactors := by
    rw [Nat.primeFactors_mul hp.ne_zero hm.ne',hp.primeFactors,singleton_union]
  rw [supported_zero (show p ∈ (p*m).primeFactors by simp [he]) out,zero_add]
  by_cases h : p ∈ m.primeFactors
  · rw [supported_zero h out,add_zero,supported,he,insert_eq_of_mem h]; rfl
  · rw [supported_same h,supported,he,prod_insert h,ite_eq_left (mem_insert_self _ _),
      supported_same (P := P) h|>.symm]
    simp only [supported,two_mul]

private theorem supported_eq {P : Finset ℕ} {n p : ℕ}
    (hn : 0 < n) (hp : p.Prime) (out : p ∉ P) :
    supported (insert p P) n = supported P n +
      if p ∣ n then supported (insert p P) (n/p) + supported P (n/p) else 0 := by
  by_cases h : p ∣ n
  · obtain ⟨m,rfl⟩ := h
    rw [ite_eq_left (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hp.pos]
    exact supported_mul (Nat.pos_of_mul_pos_left hn) hp out
  · rw [ite_eq_right h,add_zero]
    exact supported_same (fun hm => h (Nat.mem_primeFactors.mp hm).2.1)

private def total (P : Finset ℕ) (N : ℕ) := ∑ d ∈ segment N, supported P d / (d:ℝ)

private theorem total_nonneg (P : Finset ℕ) (N : ℕ) : 0 ≤ total P N :=
  sum_nonneg fun d _ => div_nonneg (supported_nonneg _ _) (by positivity)

private theorem total_step {P : Finset ℕ} {p : ℕ} (hp : p.Prime) (out : p ∉ P) (N : ℕ) :
    total (insert p P) N ≤ total P N + (total (insert p P) N + total P N) / p := by
  let f := fun n : ℕ => (supported (insert p P) (n/p) + supported P (n/p)) / (n:ℝ)
  have he : total (insert p P) N =
      total P N + ∑ n ∈ multiples (segment N) p, f n := by
    rw [total,total,multiples,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro n hn
    rw [supported_eq (mem_Icc.mp hn).1 hp out,add_div,ite_div,zero_div]
  conv_lhs => rw [he]
  apply add_le_add_right
  have h := segment_mul_sum N hp.pos f
  rw [Nat.floor_natCast,Nat.floor_div_natCast,Nat.floor_natCast] at h
  rw [h,total,total,← sum_add_distrib,sum_div]
  have sub : segment (N/p) ⊆ segment N := Icc_subset_Icc_right (Nat.div_le_self _ _)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun d _ _ =>
    div_nonneg (add_nonneg (div_nonneg (supported_nonneg _ _) (by positivity))
      (div_nonneg (supported_nonneg _ _) (by positivity))) (by positivity)))
  exact le_of_eq (sum_congr rfl fun d _ => by
    unfold f
    rw [Nat.mul_div_cancel_left _ hp.pos,Nat.cast_mul]
    ring)

private theorem local_factor {p : ℕ} (hp : p.Prime) :
    ((p:ℝ)+1)/(p-1) ≤ exp (4*(p:ℝ)⁻¹) := by
  have hl : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have pp : (0:ℝ) < p := by linarith
  have pm : (0:ℝ) < p-1 := by linarith
  apply le_trans _ (Real.add_one_le_exp _)
  field_simp
  linarith

private theorem total_bound {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (N : ℕ) :
    total P N ≤ exp (4 * mass P) := by
  induction P using Finset.induction_on with
  | empty =>
    have h (d : ℕ) (hd : d ∈ segment N) :
        supported ∅ d / (d:ℝ) ≤ if d = 1 then 1 else 0 := by
      by_cases he : d = 1
      · simp [he,supported]
      obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd he
      have hm := Nat.mem_primeFactors.mpr ⟨hp,hpd,Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hd).1⟩
      rw [supported_zero hm (notMem_empty _),zero_div,ite_eq_right he]
    exact (sum_le_sum h).trans (by simp [mass]; split <;> simp)
  | @insert p P out ih =>
    have hp := hP p (mem_insert_self _ _)
    have hq := ih (fun q hq => hP q (mem_insert_of_mem hq))
    have pm : (0:ℝ) < p-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
    have pp : (0:ℝ) < p := by exact_mod_cast hp.pos
    have hstep := sub_le_iff_le_add'.mpr (total_step hp out N)
    rw [le_div_iff₀ pp] at hstep
    have hu : total (insert p P) N ≤ ((p:ℝ)+1)/(p-1) * total P N := by
      rw [div_mul_eq_mul_div,le_div_iff₀ pm]
      linarith
    have hm : mass (insert p P) = (p:ℝ)⁻¹ + mass P := by rw [mass,sum_insert out]; rfl
    rw [hm,mul_add,exp_add]
    exact hu.trans (mul_le_mul (local_factor hp) hq (total_nonneg _ _) (exp_pos _).le)

theorem major_mass (h : Sign) (N : ℕ) :
    ∑ d ∈ segment N, h.major d / (d:ℝ) ≤ exp (4*mass (h.negPrimes N)) := by
  have hP (p : ℕ) (hp : p ∈ h.negPrimes N) :=
    Nat.prime_of_mem_primesLE (h.mem_negPrimes.mp hp).1
  apply le_trans _ (total_bound hP N)
  apply le_of_eq
  refine sum_congr rfl fun d hd => congrArg (· / (d:ℝ)) ?_
  apply prod_congr rfl
  intro p hp
  obtain ⟨pr,dvd,_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨lo,hi⟩ := mem_Icc.mp hd
  have hh := Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd lo dvd).trans hi,pr⟩
  rcases h.unit p with e|e <;> norm_num [h.mem_negPrimes,e,hh]

end
end KiwiLean.R199.Sign
