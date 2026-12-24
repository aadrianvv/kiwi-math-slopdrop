import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# R401 §7: exact adjacent-drop and descending-half arithmetic

This file computes the threshold once the first strict-drop prefix is
the first `i+3` binary monomials. It also verifies the actual degree-count
arithmetic of the separately described two-variable candidate. Neither
colex minimization nor realization as an apolar algebra is assumed to
be proved by these numerical lemmas.
-/

namespace KiwiLean.R401.AdjacentDropClosedForms

open Finset
open scoped BigOperators

/-- The degree-`l` shadow size of the first strict-drop binary prefix. -/
def binaryShadow (i l : ℕ) : ℕ := min (l+1) (i+3)

/-- The two exact sums in (12) at the first strict drop. -/
def firstDropCost (d i : ℕ) : ℕ :=
  (∑ l ∈ range (d-i+1), binaryShadow i l) + ∑ l ∈ range (i+1), binaryShadow i l

private theorem sum_range_succValues (m : ℕ) :
    (∑ l ∈ range m, (l+1)) = (m+1).choose 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      change (m+1).choose 2 + (m+1) = (m+1+1).choose 2
      rw [Nat.choose_succ_succ' (m+1) 1, Nat.choose_one_right, Nat.add_comm]

private theorem twice_choose_succ_two (m : ℕ) :
    2*(m+1).choose 2 = m*(m+1) := by
  induction m with
  | zero => decide
  | succ m ih =>
      rw [Nat.choose_succ_succ' (m+1) 1, Nat.choose_one_right, Nat.mul_add, ih]
      ring

theorem shadow_sum_of_le {i m : ℕ} (small : m ≤ i+3) :
    (∑ l ∈ range m, binaryShadow i l) = (m+1).choose 2 := by
  rw [← sum_range_succValues]
  refine Finset.sum_congr rfl fun l hl => ?_
  exact min_eq_left ((Nat.succ_le_of_lt (mem_range.mp hl)).trans small)

theorem shadow_sum_after_cut (i r : ℕ) :
    (∑ l ∈ range (i+2+r), binaryShadow i l) = (i+3).choose 2 + r*(i+3) := by
  induction r with
  | zero => simpa using (shadow_sum_of_le (i := i) (m := i+2) (by omega))
  | succ r ih =>
      rw [Nat.add_succ, Finset.sum_range_succ, ih]
      have flat : binaryShadow i (i+2+r) = i+3 := min_eq_right (by omega)
      rw [flat, Nat.succ_mul, Nat.add_assoc]

/-- The decomposition displayed immediately before the simplified
first-drop formula in the manuscript: two triangles and a constant block. -/
theorem firstDropCost_choose {d i : ℕ} (half : 2*(i+1) ≤ d) :
    firstDropCost d i =
      (i+2).choose 2 + (i+3).choose 2 + (d-2*i-1)*(i+3) := by
  have split : d-i+1 = i+2+(d-2*i-1) := by omega
  unfold firstDropCost
  rw [split, shadow_sum_after_cut, shadow_sum_of_le (i := i) (m := i+1) (by omega)]
  rw [show i+1+1=i+2 by omega]
  omega

/-- Additive form of the first-drop formula (no truncated subtraction). -/
theorem firstDropCost_balance {d i : ℕ} (half : 2*(i+1) ≤ d) :
    firstDropCost d i + i^2 + 3*i = d*(i+3)+1 := by
  let r := d-2*i-1
  have hd : d = r+2*i+1 := by dsimp [r]; omega
  have cost : firstDropCost d i = (i+1+1).choose 2 + (i+2+1).choose 2 + r*(i+3) :=
    firstDropCost_choose half
  have twice : 2*(firstDropCost d i + i^2 + 3*i) = 2*(d*(i+3)+1) := by
    rw [cost]
    simp only [Nat.mul_add, twice_choose_succ_two]
    rw [hd]
    ring
  omega

/-- Literal closed-form natural-number expression printed in §7. -/
theorem firstDropCost_closed {d i : ℕ} (half : 2*(i+1) ≤ d) :
    firstDropCost d i = d*(i+3)-i^2-3*i+1 := by
  have balance := firstDropCost_balance half
  have bound : i^2+3*i ≤ d*(i+3) := by
    have mul := Nat.mul_le_mul_right (i+3) (show i≤d by omega)
    have eq : i*(i+3) = i^2+3*i := by ring
    rwa [eq] at mul
  omega

/-- The two-variable order-ideal degree counts printed in §7.
The formula is only used through degree `d-1`. -/
def candidateCount (d i l : ℕ) : ℕ :=
  if l ≤ d-i then binaryShadow i l else d+3-l

def cumulative (d i l : ℕ) : ℕ := ∑ r ∈ range (l+1), candidateCount d i r

/-- The numerical candidate profile, on the positive degrees below the socle. -/
def candidateHilbert (d i r : ℕ) : ℕ := cumulative d i r + cumulative d i (d-r)

private theorem cumulative_succ (d i r : ℕ) :
    cumulative d i (r+1) = cumulative d i r + candidateCount d i (r+1) := by
  unfold cumulative
  rw [Finset.sum_range_succ]

theorem candidate_degree_count_gap {d i r : ℕ} (half : 2*(i+1) ≤ d)
    (lower : 2 ≤ r) (upper : r ≤ i+1) :
    candidateCount d i (d-r+1) = candidateCount d i r + 1 := by
  have low : candidateCount d i r = r+1 := by
    rw [candidateCount, ite_eq_left (by omega), binaryShadow, min_eq_left (by omega)]
  rw [low]
  by_cases edge : r = i+1
  · have index : d-r+1 = d-i := by omega
    rw [index, candidateCount, ite_eq_left le_rfl, binaryShadow, min_eq_right (by omega)]
    omega
  · rw [candidateCount, ite_eq_right (by omega)]
    omega

/-- The displayed profile drops by exactly one from degree 1 through degree i+1. -/
theorem candidateHilbert_drop {d i r : ℕ} (half : 2*(i+1) ≤ d)
    (lower : 2 ≤ r) (upper : r ≤ i+1) :
    candidateHilbert d i (r-1) = candidateHilbert d i r + 1 := by
  have next := cumulative_succ d i (r-1)
  rw [show r-1+1=r by omega] at next
  have reflected : d-(r-1) = d-r+1 := by omega
  unfold candidateHilbert
  rw [reflected, cumulative_succ, next, candidate_degree_count_gap half lower upper]
  omega

theorem candidateHilbert_first {d i r : ℕ} (half : 2*(i+1) ≤ d)
    (lower : 1 ≤ r) (upper : r ≤ i+1) :
    candidateHilbert d i 1 = candidateHilbert d i r + (r-1) := by
  have aux (n : ℕ) (within : n ≤ i) :
      candidateHilbert d i 1 = candidateHilbert d i (n+1) + n := by
    induction n with
    | zero => simp
    | succ n ih =>
        have earlier := ih (by omega)
        have next := candidateHilbert_drop half (r := n+2) (by omega) (by omega)
        rw [show n+2-1=n+1 by omega] at next
        change candidateHilbert d i 1 = candidateHilbert d i (n+2)+(n+1)
        omega
  have h := aux (r-1) (by omega)
  rwa [show r-1+1=r by omega] at h

theorem candidateHilbert_at_firstDrop {d i : ℕ} (half : 2*(i+1) ≤ d) :
    candidateHilbert d i i = firstDropCost d i := by
  have initialSum (m : ℕ) (bound : m ≤ d-i) :
      cumulative d i m = ∑ l ∈ range (m+1), binaryShadow i l := by
    apply Finset.sum_congr rfl
    intro l hl
    have hl' := mem_range.mp hl
    exact ite_eq_left (show l≤d-i by omega)
  unfold candidateHilbert firstDropCost
  rw [initialSum i (by omega), initialSum (d-i) le_rfl]
  omega

/-- A chain of strict decreases costs one unit for each prior drop. -/
theorem head_ge_of_earlier_drops {h : ℕ → ℕ} {r : ℕ} (hr : 0 < r)
    (earlier : ∀ k, 2 ≤ k → k ≤ r → h k < h (k-1)) :
    h r+(r-1) ≤ h 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, r=n+1 := ⟨r-1, by omega⟩
  induction n with
  | zero => simp
  | succ n ih =>
      have base := ih (by omega) (fun k hk hkn => earlier k hk (by omega))
      have last := earlier (n+2) (by omega) (by omega)
      rw [show n+2-1=n+1 by omega] at last
      change h (n+2)+(n+2-1) ≤ h 1
      omega

/-- Deduction of the full-chain lower bound from the actual last-pair
minimum, supplied separately by the adjacent-drop theorem. -/
theorem descending_half_lower_of_last_pair {d : ℕ} (socle : 4 ≤ d) {h : ℕ → ℕ}
    (earlier : ∀ k, 2 ≤ k → k ≤ d/2 → h k < h (k-1))
    (lastPair : firstDropCost d (d/2-1) ≤ h (d/2-1)) :
    firstDropCost d (d/2-1) + (d/2-2) ≤ h 1 := by
  have chain := head_ge_of_earlier_drops (r := d/2-1) (h := h) (by omega)
    (fun k hk kEnd => earlier k hk (by omega))
  omega

/-- The candidate already attains the necessary head count at the last
possible first-half pair; realization of this profile is a separate step. -/
theorem descending_half_candidate_value {d : ℕ} (socle : 4 ≤ d) :
    candidateHilbert d (d/2-1) 1 = firstDropCost d (d/2-1) + (d/2-2) := by
  let i := d/2-1
  have half : 2*(i+1) ≤ d := by dsimp [i]; omega
  have first := candidateHilbert_first half (r := i) (by dsimp [i]; omega) (by omega)
  rw [candidateHilbert_at_firstDrop half] at first
  dsimp [i] at first
  omega

/-- The final printed even-socle quadratic, for a nonvacuous chain. -/
theorem descending_half_threshold_even {f : ℕ} (nonvacuous : 2 ≤ f) :
    firstDropCost (2*f) (f-1) + (f-2) = f^2+4*f+1 := by
  let i := f-1
  have balance := firstDropCost_balance (i := i) (d := 2*f) (by dsimp [i]; omega)
  have poly : (2*f)*(i+3)+1+(f-2) = (f^2+4*f+1)+i^2+3*i := by
    obtain ⟨k, rfl⟩ : ∃ k, f=k+2 := ⟨f-2, by omega⟩
    dsimp [i]
    rw [show k+2-2=k by omega]
    ring
  change firstDropCost (2*f) i + (f-2) = f^2+4*f+1
  omega

/-- The final printed odd-socle quadratic, for a nonvacuous chain. -/
theorem descending_half_threshold_odd {f : ℕ} (nonvacuous : 2 ≤ f) :
    firstDropCost (2*f+1) (f-1) + (f-2) = f^2+5*f+3 := by
  let i := f-1
  have balance := firstDropCost_balance (i := i) (d := 2*f+1) (by dsimp [i]; omega)
  have poly : (2*f+1)*(i+3)+1+(f-2) = (f^2+5*f+3)+i^2+3*i := by
    obtain ⟨k, rfl⟩ : ∃ k, f=k+2 := ⟨f-2, by omega⟩
    dsimp [i]
    rw [show k+2-2=k by omega]
    ring
  change firstDropCost (2*f+1) i + (f-2) = f^2+5*f+3
  omega

end KiwiLean.R401.AdjacentDropClosedForms
