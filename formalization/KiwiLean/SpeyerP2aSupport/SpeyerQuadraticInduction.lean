module

public import Mathlib.Combinatorics.Matroid.Minor.Order
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Tactic

@[expose] public section

open Set Matroid Polynomial
open scoped Polynomial
namespace KiwiLean.Speyer

/-- Connectivity as the circuit condition on distinct ground elements. -/
def CircuitConnected {E : Type*} (M : Matroid E) : Prop :=
  ∀ a ∈ M.E, ∀ b ∈ M.E, a ≠ b → ∃ C, M.IsCircuit C ∧ a ∈ C ∧ b ∈ C

theorem two_coefficient_product (p q : ℝ[X]) (hp : p.coeff 0 = 0) (hq : q.coeff 0 = 0) :
    (p*q).coeff 2 = p.coeff 1 * q.coeff 1 := by
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty]
  norm_num [hp,hq]

theorem one_coefficient_product_zero (p q : ℝ[X]) (hp : p.coeff 0 = 0) (hq : q.coeff 0 = 0) :
    (p*q).coeff 1 = 0 := by
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty]
  norm_num [hp,hq]

theorem product_quadratic_nonneg (ps : List ℝ[X])
    (h0 : ∀ p ∈ ps, p.coeff 0 = 0) (h1 : ∀ p ∈ ps, 0 ≤ p.coeff 1)
    (h2 : ∀ p ∈ ps, 0 ≤ p.coeff 2) : 0 ≤ ps.prod.coeff 2 := by
  cases ps with
  | nil => norm_num [Polynomial.coeff_one]
  | cons p ps =>
    cases ps with
    | nil => simpa using h2 p (List.mem_singleton_self _)
    | cons q qs =>
      have hp := h0 p (List.mem_cons_self ..)
      have hq := h0 q (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only [List.prod_cons]
      have hqt : (q*qs.prod).coeff 0 = 0 := by rw [mul_coeff_zero,hq,zero_mul]
      rw [two_coefficient_product _ _ hp hqt]
      apply mul_nonneg (h1 p (List.mem_cons_self ..))
      rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty]
      norm_num [hq]
      have H : 0 ≤ qs.prod.coeff 0 := by
        cases qs with
        | nil => norm_num [Polynomial.coeff_one]
        | cons r rs =>
          have hr := h0 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
          rw [List.prod_cons,mul_coeff_zero,hr,zero_mul]
      exact mul_nonneg (h1 q (List.mem_cons_of_mem _ (List.mem_cons_self ..))) H

variable {E : Type*} [Finite E]

/-- Connected induction on the actual ground cardinality; the step
hypotheses are the mixed sign theorem and the published series/parallel
equalities in precisely the cases in which they are used. -/
theorem connected_quadratic_induction
    (g : Matroid E → ℝ[X])
    (small : ∀ M, M.E.ncard ≤ 2 → 0 ≤ (g M).coeff 2)
    (step : ∀ (M : Matroid E), CircuitConnected M → 2 < M.E.ncard →
      ∀ e ∈ M.E,
        let D := M ＼ {e}
        let K := M ／ {e}
        (CircuitConnected D ∧ CircuitConnected K ∧ (g D).coeff 2 + (g K).coeff 2 ≤ (g M).coeff 2) ∨
          (CircuitConnected D ∧ (g M).coeff 2 = (g D).coeff 2) ∨
          (CircuitConnected K ∧ (g M).coeff 2 = (g K).coeff 2))
    (M : Matroid E) (hc : CircuitConnected M) :
    0 ≤ (g M).coeff 2 := by
  classical
  induction h : M.E.ncard using Nat.strong_induction_on generalizing M with
  | h n ih =>
    by_cases hn : n ≤ 2
    · exact small M (h ▸ hn)
    · have hm : 2 < M.E.ncard := h ▸ Nat.lt_of_not_ge hn
      have he : M.E.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨e,he⟩ := he
      let D := M ＼ {e}
      let K := M ／ {e}
      have hD : D.E.ncard < n := by
        change (M ＼ {e}).E.ncard < n
        rw [Matroid.delete_ground]
        exact h ▸ Set.ncard_sdiff_singleton_lt_of_mem he
      have hK : K.E.ncard < n := by
        change (M ／ {e}).E.ncard < n
        rw [Matroid.contract_ground]
        exact h ▸ Set.ncard_sdiff_singleton_lt_of_mem he
      have hcase := step M hc hm e he
      rcases hcase with ⟨hDc,hKc,hpos⟩|⟨hDc,heq⟩|⟨hKc,heq⟩
      · exact (add_nonneg (ih _ hD D hDc rfl) (ih _ hK K hKc rfl)).trans hpos
      · rw [heq]
        exact ih _ hD D hDc rfl
      · rw [heq]
        exact ih _ hK K hKc rfl

/-- The connected-minor monotonicity step uses the preservation of a
given connected minor under one suitable deletion or contraction. -/
theorem connected_minor_quadratic_monotone
    (g : Matroid E → ℝ[X])
    (next : ∀ (N M : Matroid E), N ≤m M → N ≠ M →
      CircuitConnected N → CircuitConnected M → 2 ≤ N.E.ncard →
      ∃ e ∈ M.E, (let D := M ＼ {e};
        CircuitConnected D ∧ N ≤m D ∧ (g D).coeff 2 ≤ (g M).coeff 2) ∨
        (let K := M ／ {e};
          CircuitConnected K ∧ N ≤m K ∧ (g K).coeff 2 ≤ (g M).coeff 2))
    (N M : Matroid E) (hNM : N ≤m M) (hN : CircuitConnected N)
    (hM : CircuitConnected M) (hsize : 2 ≤ N.E.ncard) :
    (g N).coeff 2 ≤ (g M).coeff 2 := by
  classical
  induction h : M.E.ncard using Nat.strong_induction_on generalizing M with
  | h n ih =>
    by_cases heq : N = M
    · rw [heq]
    · obtain ⟨e,he,⟨hD,hND,hg⟩|⟨hK,hNK,hg⟩⟩ := next N M hNM heq hN hM hsize
      · have hh : (M ＼ {e}).E.ncard < n := by
          rw [Matroid.delete_ground,← h]
          exact Set.ncard_sdiff_singleton_lt_of_mem he
        exact (ih _ hh _ hND hD rfl).trans hg
      · have hh : (M ／ {e}).E.ncard < n := by
          rw [Matroid.contract_ground,← h]
          exact Set.ncard_sdiff_singleton_lt_of_mem he
        exact (ih _ hh _ hNK hK rfl).trans hg

omit [Finite E] in
/-- Disconnected positivity follows from the actual connected component
polynomial factorization (the factors are supplied by the direct-sum theorem). -/
theorem arbitrary_quadratic_from_components
    (g : Matroid E → ℝ[X])
    (hc : ∀ M, CircuitConnected M → 0 ≤ (g M).coeff 2)
    (hcomp : ∀ M, ¬ CircuitConnected M → g M = 0 ∨
      ∃ Ms : List (Matroid E), (∀ N ∈ Ms, CircuitConnected N) ∧
        (∀ N ∈ Ms, (g N).coeff 0 = 0 ∧ 0 ≤ (g N).coeff 1) ∧
        g M = (Ms.map g).prod) :
    ∀ M, 0 ≤ (g M).coeff 2 := by
  classical
  intro M
  by_cases h : CircuitConnected M
  · exact hc M h
  · rcases hcomp M h with h0 | ⟨Ms,hC,hL,hM⟩
    · rw [h0,coeff_zero]
    · rw [hM]
      apply product_quadratic_nonneg
      · intro p hp
        obtain ⟨N,hN,rfl⟩ := List.mem_map.mp hp
        exact (hL N hN).1
      · intro p hp
        obtain ⟨N,hN,rfl⟩ := List.mem_map.mp hp
        exact (hL N hN).2
      · intro p hp
        obtain ⟨N,hN,rfl⟩ := List.mem_map.mp hp
        exact hc N (hC N hN)

#print axioms connected_quadratic_induction
#print axioms connected_minor_quadratic_monotone
#print axioms arbitrary_quadratic_from_components
end KiwiLean.Speyer
