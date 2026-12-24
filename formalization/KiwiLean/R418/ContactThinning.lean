import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Push

/-! R418 §5, combinatorial heart of Lemma 2. Uniformly many exceptions
can be designated by each row; thin to an actual *infinite* set of rows
on which no inter-row designation in either direction survives. This proof
uses a bounded-degree induction and does not invoke an infinite-Ramsey axiom. -/
namespace KiwiLean.R418

open Finset

/-- Infinite thinning when each individual row has finite incoming and
outgoing designations. Incoming counts need not be uniformly bounded. -/
private theorem locally_finite_thinning (T : Set ℕ) (hT : T.Infinite) (bad : ℕ → Finset ℕ)
    (fin : ∀ a ∈ T, {x | x ∈ T ∧ a ∈ bad x}.Finite) :
    ∃ U ⊆ T, U.Infinite ∧ ∀ x ∈ U, ∀ y ∈ U, x ≠ y → y ∉ bad x := by
  classical
  have jump (m : ℕ) : ∃ t ∈ T, m < t ∧ ∀ i ≤ m, i ∈ T → t ∉ bad i ∧ i ∉ bad t := by
    let ban (i : ℕ) := if hi : i ∈ T then bad i ∪ (fin i hi).toFinset else ∅
    let Z := range (m+1) ∪ (range (m+1)).biUnion ban
    obtain ⟨t,ht,hoff⟩ := (hT.sdiff Z.finite_toSet).nonempty
    have hz : t ∉ Z := hoff
    have high : m < t := by
      by_contra! h; exact hz (mem_union_left _ (mem_range.mpr (by omega)))
    refine ⟨t,ht,high,?_⟩
    intro i hi hin
    have away : t ∉ ban i := fun H => hz (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),H⟩))
    rw [show ban i = bad i ∪ (fin i hin).toFinset from dite_eq_left hin] at away
    exact ⟨fun h => away (mem_union_left _ h), fun h => away (mem_union_right _
      ((fin i hin).mem_toFinset.mpr ⟨ht,h⟩))⟩
  choose f hf hgt havoid using jump
  obtain ⟨x,hx⟩ := hT.nonempty
  let a : ℕ → ℕ := fun n => f^[n] x
  have step (i : ℕ) : a (i+1) = f (a i) := Function.iterate_succ_apply' f i x
  have mono : StrictMono a := strictMono_nat_of_lt_succ (fun i => (step i) ▸ hgt (a i))
  have inside (i : ℕ) : a i ∈ T := by cases i with
    | zero => exact hx
    | succ i => rw [step]; exact hf _
  have apart {i j : ℕ} (h : i < j) : a j ∉ bad (a i) ∧ a i ∉ bad (a j) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    rw [step]
    exact havoid (a j) (a i) (mono.monotone (by omega)) (inside i)
  refine ⟨Set.range a,fun _ ⟨i,hi⟩ => hi ▸ inside i, Set.infinite_range_of_injective mono.injective,?_⟩
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h
  rcases Nat.lt_or_gt_of_ne (fun he : i = j => h (congrArg a he)) with H | H
  · exact (apart H).1
  · exact (apart H).2

/-- Infinite free subset for any uniform finite outdegree. If one row
receives infinitely many designations, restrict to those senders and drop
that shared exception, reducing the bound by one; otherwise greedy thinning
applies. This proves the infinite selection used between the two patches. -/
theorem bounded_designation_thinning (K : ℕ) (T : Set ℕ) (hT : T.Infinite)
    (bad : ℕ → Finset ℕ) (deg : ∀ x ∈ T, (bad x).card ≤ K) :
    ∃ U ⊆ T, U.Infinite ∧ ∀ x ∈ U, ∀ y ∈ U, x ≠ y → y ∉ bad x := by
  classical
  induction K generalizing T bad with
  | zero =>
    refine ⟨T,Set.Subset.rfl,hT,?_⟩
    intro x hx y _ _; rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero (deg x hx))]; exact notMem_empty _
  | succ k ih =>
    by_cases finiteIn : ∀ a ∈ T, {x | x ∈ T ∧ a ∈ bad x}.Finite
    · exact locally_finite_thinning T hT bad finiteIn
    push Not at finiteIn
    obtain ⟨a,_,ha⟩ := finiteIn
    let S := {x | x ∈ T ∧ a ∈ bad x} \ {a}
    have hs : S.Infinite := ha.sdiff (Set.finite_singleton a)
    have low (x : ℕ) (hx : x ∈ S) : ((bad x).erase a).card ≤ k := by
      have H := deg x hx.1.1
      rw [card_erase_of_mem hx.1.2]
      omega
    obtain ⟨U,hu,hU,hfree⟩ := ih S hs (fun x => (bad x).erase a) low
    refine ⟨U,fun x hx => (hu hx).1.1,hU,?_⟩
    intro x hx y hy hxy hbad
    exact hfree x hx y hy hxy (mem_erase.mpr ⟨(hu hy).2,hbad⟩)

end KiwiLean.R418
