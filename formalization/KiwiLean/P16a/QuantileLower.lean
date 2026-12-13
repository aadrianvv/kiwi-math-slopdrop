module

public import KiwiLean.P16a.Pool
public import KiwiLean.P16a.PrimesGrowth

/-! A lower bound from the spacing of adjacent prime-factor counts. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset Filter Real
open scoped Nat.Prime

private lemma factorial_prod_lower (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) :
    S.card.factorial ≤ ∏ p ∈ S, p := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert p S hp ih =>
    have hn : p ∉ S := fun h => (hp p h).false
    have hu : insert p S ⊆ Icc 1 p := by
      intro q hq
      refine mem_Icc.mpr ⟨hS q hq,?_⟩
      rcases mem_insert.mp hq with rfl | h
      · exact le_rfl
      exact (hp q h).le
    have hc := card_le_card hu
    rw [card_insert_of_notMem hn, Nat.card_Icc] at hc
    rw [card_insert_of_notMem hn, Nat.factorial_succ, prod_insert hn]
    exact Nat.mul_le_mul (by omega) (ih (fun q hq => hS q (mem_insert_of_mem hq)))

/-- Removing any one prime leaves a product of at least (r-2)! when the
integer has at least r-1 distinct prime factors. -/
theorem quantile_prime_cutoff {n x r : ℕ} (hx : x ∈ Icc 1 n)
    (hr : r-1 ≤ x.primeFactors.card) :
    x.primeFactors ⊆ Nat.primesLE (n/(r-2).factorial) := by
  intro p hp
  obtain ⟨hx₁,hxn⟩ := mem_Icc.mp hx
  refine Nat.mem_primesLE.mpr ⟨(Nat.le_div_iff_mul_le (Nat.factorial_pos _)).mpr ?_,
    Nat.prime_of_mem_primeFactors hp⟩
  have hc : r-2 ≤ (x.primeFactors.erase p).card := by rw [card_erase_of_mem hp]; omega
  have he := factorial_prod_lower (x.primeFactors.erase p) (fun q hq =>
    (Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2).pos)
  refine (Nat.mul_le_mul_left p ((Nat.factorial_le hc).trans he)).trans ?_
  rw [mul_comm,prod_erase_mul _ _ hp]
  exact (Nat.le_of_dvd hx₁ (Nat.prod_primeFactors_dvd x)).trans hxn

/-- The extra layer of integers with exactly r-1 factors pays for all
primes below the cutoff. Adjoining the other primes gives the required
family size without introducing a witness on fewer than r-1 primes. -/
theorem quantile_lower_finite {n r t : ℕ} (hr : 2 ≤ r) (ht : 1 ≤ t)
    (htail : t ≤ #{x ∈ Icc 1 n | r ≤ x.primeFactors.card})
    (hlayer : n / (r-2).factorial ≤ #{x ∈ Icc 1 n | x.primeFactors.card = r-1}) :
    r - 1 ≤ f (π n+t) n := by
  let P := Nat.primesLE (n/(r-2).factorial)
  let A := {x ∈ Icc 1 n | x.primeFactors.card = r-1}
  let B := {x ∈ Icc 1 n | r ≤ x.primeFactors.card}
  have hp : P.card ≤ A.card := by
    have hh : P ⊆ Icc 1 (n/(r-2).factorial) := fun p h =>
      mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE h).pos, Nat.le_of_mem_primesLE h⟩
    exact (card_le_card hh).trans (by rw [Nat.card_Icc]; exact_mod_cast hlayer)
  have hd : Disjoint A B := by
    refine disjoint_left.mpr fun x ha hb => ?_
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    omega
  have hs : P.card + t ≤ (A ∪ B).card := by
    rw [card_union_of_disjoint hd]
    exact Nat.add_le_add hp htail
  obtain ⟨X,hX,hc⟩ := exists_subset_card_eq hs
  have hx (x : ℕ) (h : x ∈ X) : x ∈ Icc 1 n ∧ r-1 ≤ x.primeFactors.card := by
    rcases mem_union.mp (hX h) with ha | hb
    · exact ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.ge⟩
    · exact ⟨(mem_filter.mp hb).1,(Nat.sub_le _ _).trans (mem_filter.mp hb).2⟩
  have hP : P ⊆ Nat.primesLE n := Nat.primesLE_mono (Nat.div_le_self _ _)
  have hf := f_lower_pool (L := r-2) hP (fun x h => (hx x h).1)
    (fun x h => quantile_prime_cutoff (hx x h).1 (hx x h).2) hc ht
  apply le_trans (by omega : r-1 ≤ r-2+1)
  apply hf
  intro S _ hs
  have he : supported X S = ∅ := by
    refine eq_empty_of_forall_notMem fun x h => ?_
    obtain ⟨h₁,h₂⟩ := mem_supported.mp h
    have := (hx x h₁).2.trans (card_le_card h₂)
    omega
  simp [he]

/-- At the relevant quantiles the factorial dominates every fixed power
of log n. Use a single term of the exponential series at exp(4D). -/
theorem quantile_factorial {D : ℝ} (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, log (log n)/2 ≤ r →
      2 ≤ r ∧ (log n)^D ≤ ((r-2).factorial:ℝ) := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hj := tendsto_log_atTop.comp hl
  filter_upwards [hl.eventually_gt_atTop 0,hj.eventually_ge_atTop 4,
    hj.eventually_ge_atTop ((8*D + exp (4*D))/D)] with n hL h₁ h₂
  change 4 ≤ log (log n) at h₁
  change (8*D + exp (4*D))/D ≤ log (log n) at h₂
  intro r hr
  have hr' : 2 ≤ r := by exact_mod_cast (show (2:ℝ) ≤ r by linarith)
  refine ⟨hr',?_⟩
  have h := (div_le_iff₀ (by positivity)).mp
    (pow_div_factorial_le_exp _ (exp_pos (4*D)).le (r-2))
  apply (mul_le_mul_iff_right₀ (exp_pos (exp (4*D)))).mp
  refine le_trans ?_ h
  rw [rpow_def_of_pos (show 0 < log n from hL), ← exp_add, ← exp_nat_mul,
    exp_le_exp,Nat.cast_sub hr',Nat.cast_ofNat]
  linarith only [(div_le_iff₀ hD).mp h₂,mul_le_mul_of_nonneg_right hr hD.le]

theorem quantile_lower {D : ℝ} (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ r t : ℕ, log (log n)/2 ≤ r → 1 ≤ t →
      t ≤ #{x ∈ Icc 1 n | r ≤ x.primeFactors.card} →
      (n:ℝ)/(log n)^D ≤ (#{x ∈ Icc 1 n | x.primeFactors.card = r-1}:ℝ) →
      r - 1 ≤ f (π n+t) n := by
  filter_upwards [quantile_factorial hD, eventually_gt_atTop 1] with n hn hn'
  intro r t hr ht htail hlayer
  obtain ⟨hr',hf⟩ := hn r hr
  apply quantile_lower_finite hr' ht htail
  have hL : 0 < log n := log_pos (by exact_mod_cast hn')
  exact (Nat.cast_le (α := ℝ)).mp (Nat.cast_div_le.trans
    ((div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) hf).trans hlayer))

end KiwiLean.P16a
