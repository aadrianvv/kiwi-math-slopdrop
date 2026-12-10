module

public import Mathlib.Data.List.Sort
public import Mathlib.GroupTheory.Perm.Sign

/-! Canonical label order and inversion parity for the lambda-sphere certificates. -/

@[expose] public section
namespace KiwiLean.Wave14_4

open scoped BigOperators
open Equiv.Perm

/-- Column labels in the canonical order used by the certificate. -/
def canonLabels (labels : List ℤ) : List ℤ := labels.insertionSort (· ≤ ·)

def labelSign (labels : List ℤ) : ℤˣ :=
  ∏ pair ∈ finPairsLT labels.length,
    if labels[pair.1.val]?.getD 0 ≤ labels[pair.2.val]?.getD 0 then -1 else 1

/-- The parity of the number of inversions of a list of distinct labels. -/
def sortPositive (labels : List ℤ) : Bool := decide (labelSign labels = 1)

end KiwiLean.Wave14_4
