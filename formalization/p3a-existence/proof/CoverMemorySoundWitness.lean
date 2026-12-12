import CoverMemoryMachine
import Mathlib.Data.Fintype.Pigeonhole

namespace KiwiLean.P3a
open Finset
open scoped BigOperators Classical

/-- An actual cover of finite prescribed excess produces an accepting
execution in the finite cost-state machine. -/
theorem coverCostTest_of_isCoverExcess {B : Finset ℕ} {E : ℕ} (h : IsCoverExcess B E) :
    coverCostTest B E = true := by
  obtain ⟨T,N,hp,hu,hE⟩ := h
  let Tbit (t : ℕ) := decide (t ∈ T)
  let c (t : ℕ) := Nat.card (NatCoverRep B T t)
  let S (t : ℕ) := ∑ j ∈ Finset.range t, (c j - 1)
  have he (t : ℕ) : coverMemoryMass B (coverMemoryAt (B.sup id) Tbit t) (Tbit t) = c t := by
    rw [coverMemoryMass_eq_coverMass]
    have H : (fun j => (Tbit j).toNat) = coverIndicator T := by
      funext j
      by_cases hj : j ∈ T <;> simp [Tbit,coverIndicator,hj]
    rw [H,coverMass_indicator_eq_card]
  have hc (t : ℕ) : 0 < c t := by
    let := hp t
    let := natCoverRep_finite_of_finset B T t
    exact Nat.card_pos
  have hc1 (t : ℕ) (ht : N ≤ t) : c t = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨hu t ht,hp t⟩
  have hSN (t : ℕ) (ht : N ≤ t) : S t = E := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
    unfold S
    rw [Finset.sum_range_add]
    have H : (∑ j ∈ Finset.range k, (c (N+j)-1))=0 :=
      Finset.sum_eq_zero fun j _ => by simp only [hc1 _ (Nat.le_add_right _ _),Nat.sub_self]
    rw [H,add_zero,hE]
  have hSE (t : ℕ) : S t ≤ E := by
    by_cases ht : N ≤ t
    · exact (hSN t ht).le
    · rw [hE]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
        (fun _ _ _ => Nat.zero_le _)
  let state (t : ℕ) : CoverCostState B E :=
    (coverMemoryAt (B.sup id) Tbit t, ⟨S t, Nat.lt_succ_iff.mpr (hSE t)⟩)
  have hzero : state 0 = coverCostInitial B E := by
    refine Prod.ext (coverMemoryAt_zero (B.sup id) Tbit) ?_
    apply Fin.ext
    simp [state,coverCostInitial,S]
  have hedge (t : ℕ) : coverCostEdge (state t) (state (t+1)) := by
    refine ⟨Tbit t,?_ ,coverMemoryAt_succ _ _ _,?_⟩
    · simpa only [state,he] using hc t
    · simp only [state,he,S,Finset.sum_range_succ]
  have hzed (t : ℕ) (ht : N ≤ t) : coverCostZeroEdge (state t) (state (t+1)) :=
    ⟨hedge t,hSN t ht,hSN _ (by omega)⟩
  have hreach (t : ℕ) : Relation.ReflTransGen coverCostEdge (coverCostInitial B E) (state t) := by
    induction t with
    | zero => rw [hzero]
    | succ t ih => exact Relation.ReflTransGen.tail ih (hedge t)
  have htail (a b : ℕ) (ha : N ≤ a) (hab : a < b) :
      Relation.TransGen coverCostZeroEdge (state a) (state b) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hab.le
    have H (k : ℕ) : Relation.TransGen coverCostZeroEdge (state a) (state (a+k+1)) := by
      induction k with
      | zero => exact Relation.TransGen.single (hzed a ha)
      | succ k ih => exact Relation.TransGen.tail ih (hzed _ (by omega))
    have hd : 0 < d := by omega
    simpa only [Nat.sub_add_cancel hd, Nat.add_assoc] using H (d-1)
  obtain ⟨a,b,hab,heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun t => state (N+t))
  apply (coverCostTest_iff_machine B E).mpr
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have H := htail (N+a) (N+b) (by omega) (by omega)
    rw [←heq] at H
    exact ⟨_,hreach _,H⟩
  · have H := htail (N+b) (N+a) (by omega) (by omega)
    rw [heq] at H
    exact ⟨_,hreach _,H⟩

#print axioms coverCostTest_of_isCoverExcess
end KiwiLean.P3a
