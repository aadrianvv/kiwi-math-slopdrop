import KiwiLean.S0047.Middle27SingleArithmetic
import KiwiLean.S0047.FiniteOracle26NativeChars
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! True degree-27 target evaluations. These are literal copies of the original
conjugacy weight, square map and two-row Specht evaluator. No source character
other than the separately checked identity dimension enters the certificate. -/
namespace KiwiLean.S0047.Middle27True
open Finset

def cutType (v : List ℕ) : Multiset ℕ := (v : Multiset ℕ).filter (2 ≤ ·)
def squarePiece (r k : ℕ) : Multiset ℕ := if k ∣ r then 0 else Multiset.replicate (k.gcd r) (k/k.gcd r)
def squareType (u : Multiset ℕ) := u.bind (squarePiece 2)
def den (u : Multiset ℕ) : ℕ := (27-u.sum).factorial * u.prod * ∏ j ∈ u.toFinset, (u.count j).factorial
def weight (u : Multiset ℕ) : ℕ := if u.sum≤27 ∧ ∀ j ∈ u, 2≤j then Nat.factorial 27 / den u else 0
def eps (u : Multiset ℕ) : ℤ := (-1)^(u.sum+u.card)
def value (v : List ℕ) : ℤ := eps (cutType v)*FiniteAtlas26.NativeChars.directEndpoint [14,13] v

def terms (u : Multiset ℕ) (v : ℤ) : ℤ × ℤ × ℤ :=
  let bad : ℤ := if eps u ≠ -1 ∧ v < -25194 then 1 else 0
  let w : ℤ := weight u
  let q := squareType u
  if q = 0 then (bad,w*v,0) else (bad,0,w * |v| * (Nat.sqrt (den q):ℤ))

def stats (r : List ℕ) := terms (cutType r) (value r)

end KiwiLean.S0047.Middle27True
