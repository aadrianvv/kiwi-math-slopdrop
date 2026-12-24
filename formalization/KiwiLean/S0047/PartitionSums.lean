import KiwiLean.S0047.RimRows
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram

namespace KiwiLean.S0047
open Finset

/-- Bounded row enumeration, including each partition precisely once, can be substituted for an
abstract sum over the complete partition type. -/
theorem sum_partition_rows {A : Type*} [AddCommMonoid A] (n : ℕ) (f : List ℕ → A) :
    ((partitionRows n n).map f).sum =
      ∑ p : Nat.Partition n, f (YoungDiagram.ofPartition p).rowLens := by
  classical
  let R : Nat.Partition n → List ℕ := fun p => (YoungDiagram.ofPartition p).rowLens
  have inj : Function.Injective R := by
    intro x y he
    apply Nat.Partition.ext
    have h := congrArg (fun l : List ℕ => (l : Multiset ℕ)) he
    simpa [R,YoungDiagram.rowLens_ofPartition_eq_sort_parts] using h
  have e : (partitionRows n n).toFinset = univ.image R := by
    ext v
    rw [List.mem_toFinset,mem_image]
    constructor
    · intro hv
      have h := (mem_partitionRows _ _ _).mp hv
      let p : Nat.Partition n := ⟨v,fun {a} ha => (h.2.2 a ha).1,by simpa using h.1⟩
      refine ⟨p, mem_univ _, ?_⟩
      change (YoungDiagram.ofPartition p).rowLens = v
      rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts]
      change (v : Multiset ℕ).sort (· ≥ ·) = v
      exact (List.mergeSort_eq_self (· ≥ ·) h.2.1.pairwise)
    · rintro ⟨p,_,rfl⟩
      simpa only [YoungDiagram.card_ofPartition] using rowLens_in_partitionRows (YoungDiagram.ofPartition p)
  rw [← List.sum_toFinset f (partitionRows_nodup n n), e, Finset.sum_image]
  exact fun _ _ _ _ h => inj h

#print axioms sum_partition_rows
end KiwiLean.S0047
