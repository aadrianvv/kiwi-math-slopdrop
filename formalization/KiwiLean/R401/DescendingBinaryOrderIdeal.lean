import KiwiLean.R401.AdjacentDropClosedForms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# R401 §7: the actual finite two-variable order ideal

On level l, choose exactly the displayed number of monomials, starting
with exponent 0 of the second variable. Divisor-closedness uses the
uniform bound on the first part and the decreasing last part, rather
than any assumption of contiguous global colex order. The filtration
cardinal is exactly the cumulative profile in the manuscript.
-/

namespace KiwiLean.R401.DescendingBinaryOrderIdeal

open Finset AdjacentDropClosedForms
open scoped BigOperators

noncomputable section

/-- The exponent vector of x^(l-b)y^b. Used only for b ≤ l. -/
private def exponentEmbedding (l : ℕ) : ℕ ↪ (Fin 2 → ℕ) where
  toFun b := ![l-b, b]
  inj' := fun _ _ eq => congrFun eq (1 : Fin 2)

private def slice (d i l : ℕ) : Finset (Fin 2 → ℕ) :=
  (range (candidateCount d i l)).map (exponentEmbedding l)

/-- The literal degree-truncated two-variable order ideal of §7. -/
noncomputable def orderIdeal (d i : ℕ) : Finset (Fin 2 → ℕ) :=
  (range d).biUnion (slice d i)

private theorem count_le_degree {d i l : ℕ} (half : 2*(i+1) ≤ d) :
    candidateCount d i l ≤ l+1 := by
  by_cases early : l≤d-i
  · rw [candidateCount, ite_eq_left early, binaryShadow]
    exact min_le_left _ _
  · rw [candidateCount, ite_eq_right early]
    omega

private theorem count_le_cap {d i l : ℕ} (half : 2*(i+1) ≤ d) :
    candidateCount d i l ≤ i+3 := by
  by_cases early : l≤d-i
  · rw [candidateCount, ite_eq_left early, binaryShadow]
    exact min_le_right _ _
  · rw [candidateCount, ite_eq_right early]
    omega

private theorem mem_slice_iff {d i l : ℕ} (half : 2*(i+1) ≤ d) (a : Fin 2 → ℕ) :
    a ∈ slice d i l ↔ (∑ x, a x) = l ∧ a 1 < candidateCount d i l := by
  unfold slice
  rw [Finset.mem_map, Fin.sum_univ_two]
  constructor
  · rintro ⟨b, hb, rfl⟩
    have bLess := mem_range.mp hb
    have fits : b≤l := by
      have cap := count_le_degree (l := l) half
      omega
    change l-b+b=l ∧ b<candidateCount d i l
    exact ⟨Nat.sub_add_cancel fits, bLess⟩
  · rintro ⟨total, hb⟩
    refine ⟨a 1, mem_range.mpr hb, ?_⟩
    ext x
    fin_cases x
    · change l-a 1=a 0
      omega
    · rfl

/-- A precise, coordinate-independent degree test for membership. -/
theorem mem_orderIdeal_iff {d i : ℕ} (half : 2*(i+1) ≤ d) (a : Fin 2 → ℕ) :
    a ∈ orderIdeal d i ↔
      (∑ x, a x) < d ∧ a 1 < candidateCount d i (∑ x, a x) := by
  unfold orderIdeal
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨l, hl, present⟩
    obtain ⟨eq, lt⟩ := (mem_slice_iff half a).1 present
    rw [eq]
    exact ⟨mem_range.mp hl, lt⟩
  · rintro ⟨degree, exponent⟩
    exact ⟨∑ x, a x, mem_range.mpr degree, (mem_slice_iff half a).2 ⟨rfl, exponent⟩⟩

theorem orderIdeal_nonempty {d i : ℕ} (half : 2*(i+1) ≤ d) :
    (orderIdeal d i).Nonempty := by
  refine ⟨0, (mem_orderIdeal_iff half _).2 ?_⟩
  simp only [Pi.zero_apply, Finset.sum_const_zero]
  refine ⟨by omega, ?_⟩
  simp only [candidateCount, zero_le, ite_eq_left, binaryShadow, zero_add, lt_min_iff]
  omega

/-- The actual input required by homogenization: every member has
degree at most d−1. -/
theorem orderIdeal_fits {d i : ℕ} (half : 2*(i+1) ≤ d) :
    ∀ a ∈ orderIdeal d i, (∑ x, a x) ≤ d-1 := by
  intro a ha
  have ha' := ((mem_orderIdeal_iff half a).1 ha).1
  omega

/-- Genuine closure under coordinatewise divisibility. -/
theorem orderIdeal_downward {d i : ℕ} (half : 2*(i+1) ≤ d) :
    ∀ a ∈ orderIdeal d i, ∀ b : Fin 2 → ℕ, (∀ x, b x ≤ a x) → b ∈ orderIdeal d i := by
  intro a ha b hb
  obtain ⟨aFits, aSecond⟩ := (mem_orderIdeal_iff half a).1 ha
  have degrees : (∑ x, b x) ≤ (∑ x, a x) := Finset.sum_le_sum fun x _ => hb x
  refine (mem_orderIdeal_iff half b).2 ⟨degrees.trans_lt aFits, ?_⟩
  by_cases early : (∑ x, b x) ≤ d-i
  · rw [candidateCount, ite_eq_left early, binaryShadow, lt_min_iff]
    refine ⟨?_, (hb 1).trans_lt (aSecond.trans_le (count_le_cap half))⟩
    rw [Fin.sum_univ_two]
    omega
  · have later : ¬ (∑ x, a x) ≤ d-i := fun h => early (degrees.trans h)
    rw [candidateCount, ite_eq_right later] at aSecond
    rw [candidateCount, ite_eq_right early]
    exact (hb 1).trans_lt (aSecond.trans_le (Nat.sub_le_sub_left degrees _))

private theorem filter_eq_biUnion {d i r : ℕ} (half : 2*(i+1) ≤ d) (before : r < d) :
    (orderIdeal d i).filter (fun a => (∑ x, a x) ≤ r) =
      (range (r+1)).biUnion (slice d i) := by
  ext a
  rw [Finset.mem_filter, mem_orderIdeal_iff half a, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨-, right⟩, small⟩
    exact ⟨∑ x, a x, mem_range.mpr (by omega), (mem_slice_iff half a).2 ⟨rfl, right⟩⟩
  · rintro ⟨l, hl, mem⟩
    obtain ⟨eq, small⟩ := (mem_slice_iff half a).1 mem
    have lt := mem_range.mp hl
    rw [eq]
    exact ⟨⟨by omega, small⟩, by omega⟩

/-- The exact count used by the generic homogenized tagged construction. -/
theorem orderIdeal_filtration_card {d i r : ℕ} (half : 2*(i+1) ≤ d) (before : r < d) :
    ((orderIdeal d i).filter (fun a => (∑ x, a x) ≤ r)).card = cumulative d i r := by
  rw [filter_eq_biUnion half before, Finset.card_biUnion]
  · unfold cumulative
    exact Finset.sum_congr rfl (fun l _ => by simp [slice])
  · intro l _ m _ different
    change Disjoint (slice d i l) (slice d i m)
    rw [Finset.disjoint_left]
    intro a al am
    have leq := ((mem_slice_iff half a).1 al).1
    have meq := ((mem_slice_iff half a).1 am).1
    exact different (leq.symm.trans meq)

end

end KiwiLean.R401.DescendingBinaryOrderIdeal
