module

public import KiwiLean.P16a.QuantileOneFinite
public import KiwiLean.P16a.Support
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A distinguished prime power above the three-quarter threshold leaves
a small cofactor support. Repeated pairs of these supports force a witness. -/
@[expose] public section
namespace KiwiLean.P16a
open Finset Filter Real Asymptotics
open scoped Nat.Prime

namespace TransitionOne

private lemma product {x n p : ℕ} (hx : x ∈ Icc 1 n) (hp : p ∈ x.primeFactors)
    (hl : (3/4:ℝ) * log n < log (p^(x.factorization p) : ℕ)) :
    ∏ q ∈ x.primeFactors.erase p, q ≤ ⌊exp (log n / 4)⌋₊ := by
  let a := p ^ x.factorization p
  let d := ∏ q ∈ x.primeFactors.erase p, q
  have ha : 0 < a := pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hd : 0 < d := prod_pos fun q h =>
    (Nat.prime_of_mem_primeFactors (mem_erase.mp h).2).pos
  have hx' := Nat.ne_of_gt (mem_Icc.mp hx).1
  have he : a * d ≤ n := by
    calc
      _ ≤ a * ∏ q ∈ x.primeFactors.erase p, q ^ x.factorization q := by
        apply Nat.mul_le_mul_left
        refine Finset.prod_le_prod fun q h => Nat.le_self_pow ?_ _
        obtain ⟨hq,hqd,_⟩ := Nat.mem_primeFactors.mp (mem_erase.mp h).2
        exact (hq.factorization_pos_of_dvd hx' hqd).ne'
      _ = ∏ q ∈ x.primeFactors, q ^ x.factorization q :=
        mul_prod_erase _ (fun q => q ^ x.factorization q) hp
      _ = x := Nat.prod_factorization_pow_eq_self hx'
      _ ≤ n := (mem_Icc.mp hx).2
  have hh := log_le_log (by positivity : 0 < (a:ℝ) * d)
    (show (a:ℝ) * d ≤ n by exact_mod_cast he)
  rw [log_mul (by positivity) (by positivity)] at hh
  change (3/4:ℝ)*log n < log a at hl
  apply Nat.le_floor
  exact (log_le_iff_le_exp (Nat.cast_pos.mpr hd)).mp (by linarith)

private lemma room {n t : ℕ} {u : ℝ} (hn : 1 < (n:ℝ)) (ht : 0 < (t:ℝ))
    (hid : u = log ((n:ℝ)/t)) (hu : u ≤ 1/100*log n) :
    exp (log n / 4)^2 * (10*u) < (t:ℝ)/4 := by
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 4),mul_assoc]
  have h := log_pos hn
  rw [log_div (by linarith : (n:ℝ) ≠ 0) ht.ne'] at hid
  calc
    _ ≤ exp (log n / 4)^2 * exp (40*u) :=
      mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (40*u)]) (by positivity)
    _ < _ := by
      rw [sq, ← exp_add, ← exp_add, ← lt_log_iff_exp_lt ht]
      linarith

theorem finite {n R r t : ℕ} {A : Finset ℕ}
    (hroom : exp (log n / 4)^2 * R < (t:ℝ)/4)
    (hr : R/2 + 1 + 2*r ≤ R) (hA : A ⊆ Icc 1 n)
    (hc : (π n:ℝ)+(t:ℝ)/4 ≤ (A.card:ℝ))
    (h : ∀ x ∈ A, x.primeFactors.card ≤ r ∧
      ∃ p ∈ x.primeFactors, (3/4:ℝ)*log n < log (p^(x.factorization p):ℕ)) :
    Witness A R := by
  choose! p hp hl using (fun x hx => (h x hx).2)
  let S (x : ℕ) := x.primeFactors.erase (p x)
  have hn (x) (hx : x ∈ A) := primeFactors_subset hA hx (hp x hx)
  have hs (x) (_ : x ∈ A) (q) (hq : q ∈ S x) :=
    Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2
  have he (x) (hx : x ∈ A) : x.primeFactors ⊆ insert (p x) (S x) := by
    rw [show S x = x.primeFactors.erase (p x) by rfl, insert_erase (hp x hx)]
  have hsize (x) (hx : x ∈ A) : 4*(S x).card + 2 ≤ R := by
    have := (h x hx).1
    have := card_erase_add_one (hp x hx)
    unfold S
    omega
  have hh : ((A.image S).card:ℝ) ≤ exp (log n / 4) :=
    (Nat.cast_le.mpr (QuantileOne.support_count hs fun x hx =>
      product (hA hx) (hp x hx) (hl x hx))).trans (Nat.floor_le (by positivity))
  have hcnt : π n + (A.image S).card^2 * R < A.card := by
    apply (Nat.cast_lt (α := ℝ)).mp
    push_cast
    refine lt_of_lt_of_le (add_lt_add_right ?_ _) hc
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 2)
      (Nat.cast_nonneg _)).trans_lt hroom
  obtain ⟨P,hP,hpr,hcP⟩ := QuantileOne.finite p S hn hs he hsize hcnt
  obtain ⟨Q,hQ,hq,hpr'⟩ := pad_primes hpr hP
  exact ⟨Q,hq,hpr',hcP.trans_le (card_le_card (supported_mono Subset.rfl hQ))⟩

end TransitionOne

/-- Pair the members of a dense family using their distinguished primes.
Only the smallness of the deficit relative to log n is needed in this case. -/
theorem transition_one {t : ℕ → ℕ}
    (ht : ∀ᶠ n : ℕ in atTop, 1 ≤ t n ∧ t n ≤ n)
    (_hj : (fun n : ℕ => log (log n)) =o[atTop] (fun n => log ((n:ℝ)/t n)))
    (hu : (fun n : ℕ => log ((n:ℝ)/t n)) =o[atTop] (fun n => log n)) :
    ∀ᶠ n : ℕ in atTop, ∀ R : ℕ, (R:ℝ) ≤ 10*log ((n:ℝ)/t n) →
    ∀ r : ℕ, R/2 + 1 + 2*r ≤ R →
    ∀ A ⊆ Icc 1 n, (π n:ℝ)+(t n:ℝ)/4 ≤ (A.card:ℝ) →
      (∀ x ∈ A, x.primeFactors.card ≤ r ∧
        ∃ p ∈ x.primeFactors, (3/4:ℝ)*log n < log (p^(x.factorization p):ℕ)) →
      Witness A R := by
  filter_upwards [ht, eventually_gt_atTop 1, hu.bound (by norm_num : (0:ℝ)<1/100)]
    with n ht' hn hu' R hR r hr A hA hc h
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  rw [norm_eq_abs,norm_eq_abs,abs_of_pos (log_pos hn')] at hu'
  have hh := TransitionOne.room hn' (Nat.cast_pos.mpr ht'.1) rfl
    ((le_abs_self _).trans hu')
  exact TransitionOne.finite ((mul_le_mul_of_nonneg_left hR (sq_nonneg _)).trans_lt hh)
    hr hA hc h

end KiwiLean.P16a
