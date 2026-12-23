import KiwiLean.S0047.PartitionCodes
import KiwiLean.S0047.SpechtCertificate
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram

/-! Full list-coded class-sum test, with no factorial enumeration of the symmetric group. -/
namespace KiwiLean.S0047
open Finset OAI.Saxl

def rowCutType (v : List ℕ) : Multiset ℕ := (v : Multiset ℕ).filter (2 ≤ ·)

def rowClassCatalogue (n : ℕ) : Finset (Multiset ℕ) :=
  ((partitionRows n n).map rowCutType).toFinset

theorem rowClassCatalogue_eq (n : ℕ) : rowClassCatalogue n = reducedCycleTypes n := by
  ext u
  simp only [rowClassCatalogue, List.mem_toFinset, List.mem_map, reducedCycleTypes, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have h := (mem_partitionRows _ _ _).mp hv
    let p : Nat.Partition n := ⟨v, fun {a} ha => (h.2.2 a ha).1, by simpa using h.1⟩
    exact ⟨p,rfl⟩
  · rintro ⟨p, rfl⟩
    refine ⟨(YoungDiagram.ofPartition p).rowLens, ?_, ?_⟩
    · simpa only [YoungDiagram.card_ofPartition] using rowLens_in_partitionRows (YoungDiagram.ofPartition p)
    · simp [rowCutType,YoungDiagram.rowLens_ofPartition_eq_sort_parts]

def fullCycleRows (n : ℕ) (u : Multiset ℕ) : List ℕ :=
  (u + Multiset.replicate (n-u.sum) 1).sort (· ≥ ·)

theorem fullCycleRows_perm {n : ℕ} (g : Equiv.Perm (Fin n)) :
    fullCycleRows n g.cycleType = g.partition.parts.sort (· ≥ ·) := by
  simp [fullCycleRows,Equiv.Perm.parts_partition, Equiv.Perm.sum_cycleType]

noncomputable def rowNumerator (n : ℕ) (F : List ℕ → List ℕ → ℤ)
    (a t : List ℕ) (positive : Bool) : ℤ :=
  correlation (rowClassCatalogue n) (classSize n)
    (twiceSignedRow positive (fun u => F a (fullCycleRows n u))) (fun u => F t (fullCycleRows n u))

/-- A positive computable full-class pairing gives positivity in the indicated actual
tensor-flip eigenspace; the only table specification is that it evaluates Specht characters. -/
theorem signedMultiplicity_pos_of_rowNumerator {n : ℕ} {α μ : YoungDiagram}
    (a : Tableau n α) (t : Tableau n μ) (positive : Bool) (F : List ℕ → List ℕ → ℤ)
    (hx : ∀ g : Equiv.Perm (Fin n), (F α.rowLens (g.partition.parts.sort (· ≥ ·)) : ℂ) =
      (spechtRep a).character g)
    (hy : ∀ g : Equiv.Perm (Fin n), (F μ.rowLens (g.partition.parts.sort (· ≥ ·)) : ℂ) =
      (spechtRep t).character g)
    (h : 0 < rowNumerator n F α.rowLens μ.rowLens positive) : 0 < signedMultiplicity a t positive := by
  unfold rowNumerator at h
  rw [rowClassCatalogue_eq] at h
  apply signedMultiplicity_pos_of_class_certificate a t positive
    (fun u => F α.rowLens (fullCycleRows n u)) (fun u => F μ.rowLens (fullCycleRows n u))
    (fun g => by simpa only [fullCycleRows_perm] using hx g)
    (fun g => by simpa only [fullCycleRows_perm] using hy g) (reducedCycleTypes n) (by rfl) h
  simpa only [sub_self,zero_mul] using sq_pos_of_pos h

#print axioms rowClassCatalogue_eq
#print axioms signedMultiplicity_pos_of_rowNumerator
end KiwiLean.S0047
