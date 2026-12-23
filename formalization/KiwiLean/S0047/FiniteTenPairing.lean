import KiwiLean.S0047.RowClasses
import KiwiLean.S0047.PackedEnumeration
import KiwiLean.S0047.FiniteTenTable
namespace KiwiLean.S0047

/-- The same unique descending sort, but by structural insertion rather than the
well-founded merge-sort in Mathlib's default. It normalizes in the Lean kernel. -/
def insertionDesc (s : Multiset ℕ) : List ℕ :=
  Quot.liftOn s (List.insertionSort (· ≥ ·)) fun a b h =>
    ((List.perm_insertionSort (· ≥ ·) a).trans (h.trans (List.perm_insertionSort (· ≥ ·) b).symm)).eq_of_pairwise'
      (List.pairwise_insertionSort (· ≥ ·) a) (List.pairwise_insertionSort (· ≥ ·) b)

theorem insertionDesc_eq (s : Multiset ℕ) : insertionDesc s = s.sort (· ≥ ·) :=
  Quot.inductionOn s fun l => (List.mergeSort_eq_insertionSort (· ≥ ·) l).symm

def quickFullRows (n : ℕ) (u : Multiset ℕ) : List ℕ :=
  insertionDesc (u + Multiset.replicate (n-u.sum) 1)

theorem quickFullRows_eq (n : ℕ) (u : Multiset ℕ) : quickFullRows n u = fullCycleRows n u :=
  insertionDesc_eq _

noncomputable def quickRowNumerator (n : ℕ) (F : List ℕ → List ℕ → ℤ)
    (a t : List ℕ) (positive : Bool) : ℤ :=
  correlation (((quickPartitionRows n n).map rowCutType).toFinset) (classSize n)
    (twiceSignedRow positive (fun u => F a (quickFullRows n u))) (fun u => F t (quickFullRows n u))

theorem quickRowNumerator_eq (n : ℕ) (F : List ℕ → List ℕ → ℤ)
    (a t : List ℕ) (positive : Bool) :
    quickRowNumerator n F a t positive = rowNumerator n F a t positive := by
  simp [quickRowNumerator,rowNumerator,rowClassCatalogue,quickPartitionRows_eq,quickFullRows_eq]

set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
theorem ten_trivial_numerator : quickRowNumerator 10 tenChar [4,3,2,1] [10] true = 7257600 := by decide
#print axioms ten_trivial_numerator
end KiwiLean.S0047
