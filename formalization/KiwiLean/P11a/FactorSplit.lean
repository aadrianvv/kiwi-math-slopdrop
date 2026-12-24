import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic

/-! Splitting actual prime factors, including multiplicity, and selecting a
final prime while retaining another large factor in the middle block. -/

namespace KiwiLean.P11a

/-- Product of the low block, list of middle factors, list of high factors. -/
def lowFactors (n y : ℕ) := n.primeFactorsList.filter (fun p => p ≤ y)
def middleFactors (n y z : ℕ) := n.primeFactorsList.filter (fun p => y < p ∧ p ≤ z)
def highFactors (n z : ℕ) := n.primeFactorsList.filter (fun p => z < p)

private theorem list_prod_low_middle_high {y z : ℕ} (hyz : y ≤ z) (l : List ℕ) :
    (l.filter (fun p => p ≤ y)).prod *
      (l.filter (fun p => y < p ∧ p ≤ z)).prod *
      (l.filter (fun p => z < p)).prod = l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    by_cases h1 : p ≤ y
    · have h2 : ¬ y < p := by omega
      have h3 : ¬ z < p := by omega
      simp [h1, h2, h3]
      conv_rhs => rw [← ih]
      ac_rfl
    · have h2 : y < p := by omega
      by_cases h3 : p ≤ z
      · have h4 : ¬ z < p := by omega
        simp [h1, h2, h3, h4]
        conv_rhs => rw [← ih]
        ac_rfl
      · have h4 : z < p := by omega
        simp [h1, h2, h3, h4]
        conv_rhs => rw [← ih]
        ac_rfl

theorem prod_low_middle_high {n y z : ℕ} (hn : n ≠ 0) (hyz : y ≤ z) :
    (lowFactors n y).prod * (middleFactors n y z).prod * (highFactors n z).prod = n := by
  exact (list_prod_low_middle_high hyz n.primeFactorsList).trans (Nat.prod_primeFactorsList hn)

theorem middleFactors_mem {n y z p : ℕ} (hp : p ∈ middleFactors n y z) :
    p.Prime ∧ y < p ∧ p ≤ z := by
  have H := List.mem_filter.mp hp
  exact ⟨Nat.prime_of_mem_primeFactorsList H.1, of_decide_eq_true H.2⟩

theorem highFactors_mem {n z p : ℕ} (hp : p ∈ highFactors n z) :
    p.Prime ∧ z < p := by
  have H := List.mem_filter.mp hp
  exact ⟨Nat.prime_of_mem_primeFactorsList H.1, of_decide_eq_true H.2⟩

open scoped BigOperators

theorem middleFactors_length_eq (n y z : ℕ) :
    (middleFactors n y z).length =
      ∑ p ∈ n.primeFactors.filter (fun p => y < p ∧ p ≤ z), n.factorization p := by
  let l := middleFactors n y z
  have he : (l : Multiset ℕ).toFinset = n.primeFactors.filter (fun p => y < p ∧ p ≤ z) := by
    ext p
    simp [l, middleFactors]
  change (l : Multiset ℕ).card = _
  rw [← Multiset.toFinset_sum_count_eq, ← he]
  apply Finset.sum_congr rfl
  intro p hp
  have hpl : p ∈ l := by simpa using hp
  have hcond := (List.mem_filter.mp hpl).2
  rw [Multiset.coe_count]
  rw [Nat.primeFactorsList_count_eq.symm]
  exact List.count_filter hcond

/-- If the middle product exceeds the maximum with at most one large
factor, there are two large occurrences, even if they are the same prime. -/
theorem exists_two_large_factors {l : List ℕ} {T Z : ℕ}
    (hT : 1 ≤ T) (hTZ : T ≤ Z) (hl : l.length ≤ 11)
    (hZ : ∀ p ∈ l, p ≤ Z) (hprod : Z * T^10 < l.prod) :
    ∃ p ∈ l, T < p ∧ ∃ q ∈ l.erase p, T < q := by
  by_contra! h
  by_cases hex : ∃ p ∈ l, T < p
  · obtain ⟨p,hp,hpT⟩ := hex
    have hlen : (l.erase p).length ≤ 10 := by
      have hlength := List.length_erase_of_mem hp
      omega
    have hbound := List.prod_le_pow_length (l.erase p) T (h p hp hpT)
    rw [← List.prod_erase hp] at hprod
    exact (not_le_of_gt hprod) (Nat.mul_le_mul (hZ p hp)
      (hbound.trans (Nat.pow_le_pow_right (by omega) hlen)))
  · push Not at hex
    have hbound := (List.prod_le_pow_length l T hex).trans
      (Nat.pow_le_pow_right (by omega) hl)
    rw [show (11 : ℕ) = 10 + 1 by decide, pow_succ, mul_comm (T^10)] at hbound
    exact (not_le_of_gt hprod) (hbound.trans (Nat.mul_le_mul_right _ hTZ))

#print axioms prod_low_middle_high
#print axioms middleFactors_length_eq
#print axioms exists_two_large_factors

end KiwiLean.P11a
