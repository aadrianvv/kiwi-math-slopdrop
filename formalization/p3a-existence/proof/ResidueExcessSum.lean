import CoverExcessAccounting
import Mathlib.Data.Nat.Prime.Basic
namespace KiwiLean.P3a
open scoped BigOperators Classical

theorem sum_range_by_residue (F : ℕ → ℕ) (a N : ℕ) :
    (∑ j ∈ Finset.range (a*N), F j) =
      ∑ r ∈ Finset.range a, ∑ t ∈ Finset.range N, F (r+a*t) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    simp_rw [Finset.sum_range_succ]
    rw [Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    rw [Nat.add_comm]

/-- Equate counts indexed by exponents with counts indexed by the actual
cyclotomic factors. The exponent cutoff needs only dominate the orders. -/
theorem sum_prime_power_counts (D : Multiset ℕ) {p L : ℕ} (hp : p.Prime)
    (hL : ∀ n ∈ D, n ≤ L) :
    (∑ j ∈ Finset.range L, D.count (p^(j+1))) =
      (D.map (fun n => if ∃ j : ℕ, n = p^(j+1) then 1 else 0)).sum := by
  classical
  induction D using Multiset.induction_on with
  | empty => simp
  | cons n D ih =>
    have hn := hL n (Multiset.mem_cons_self _ _)
    have hD (x : ℕ) (hx : x ∈ D) := hL x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.count_cons, Multiset.map_cons, Multiset.sum_cons]
    simp_rw [Finset.sum_add_distrib,ih hD,add_comm ((D.map _).sum)]
    congr 1
    split
    · rename_i h
      obtain ⟨i,hi⟩ := h
      have hilt : i < L := by
        have h := Nat.lt_pow_self (n := i+1) hp.one_lt
        omega
      have H (j : ℕ) : p^(j+1) = n ↔ j = i := by
        rw [hi]
        rw [(pow_right_injective₀ hp.pos hp.ne_one).eq_iff]
        omega
      simp [H,Finset.sum_ite_eq',Finset.mem_range,hilt]
    · rename_i h
      have H (j : ℕ) : p^(j+1) ≠ n := fun hj => h ⟨j,hj.symm⟩
      simp [H]

#print axioms sum_range_by_residue
#print axioms sum_prime_power_counts
end KiwiLean.P3a
