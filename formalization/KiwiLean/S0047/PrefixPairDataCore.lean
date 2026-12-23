import KiwiLean.S0047.FiniteTenPairing
namespace KiwiLean.S0047
open Finset YoungDiagram OAI.Saxl
noncomputable section
def quickClassCatalogue (n : ℕ) : Finset (Multiset ℕ) := ((quickPartitionRows n n).map rowCutType).toFinset

theorem quickClassCatalogue_eq (n : ℕ) : quickClassCatalogue n = reducedCycleTypes n := by
  simpa only [quickClassCatalogue,quickPartitionRows_eq,rowClassCatalogue] using rowClassCatalogue_eq n

def rowNeedsBoth (v : List ℕ) : Bool :=
  decide (v.length ≠ 1 ∧ readRow v 0 ≠ 1 ∧ ¬(v.length=2 ∧ readRow v 1≤2))

def prefixAt (order : List (Multiset ℕ)) (k : ℕ) : Finset (Multiset ℕ) := (order.take k).toFinset

def prefixGood (n : ℕ) (X Y : Multiset ℕ → ℤ) (U : Bool → ℤ)
    (cut : Finset (Multiset ℕ)) (p : Bool) : Bool :=
  let H := twiceSignedRow p X
  let r := correlation cut (classSize n) H Y
  decide (0 < r ∧ (U p - energy cut (classSize n) H) * (n.factorial - energy cut (classSize n) Y) < r^2)

def prefixPairCheck (n : ℕ) (F : List ℕ→List ℕ→ℤ) (X : Multiset ℕ → ℤ) (U : Bool → ℤ)
    (order : List (Multiset ℕ)) (limit : List ℕ → ℕ) (v : List ℕ) : Bool :=
  let Y := fun u => F v (quickFullRows n u)
  let cut := prefixAt order (limit v)
  !rowNeedsBoth v || (prefixGood n X Y U cut true && prefixGood n X Y U cut false)

end
end KiwiLean.S0047
