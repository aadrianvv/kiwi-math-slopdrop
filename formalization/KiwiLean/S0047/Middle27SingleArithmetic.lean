import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Order.Ring.Abs

/-! Exact single-fibre certificate: only the two-column target character is used.
The statistic is computed through coefficients of the fixed-subset polynomial;
its honest-character adapter is separate from this arithmetic file. -/
namespace KiwiLean.S0047.Middle27Single
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rowsFuel : ℕ → ℕ → ℕ → List (List ℕ)
  | _, 0, _ => [[]]
  | 0, _+1, _ => []
  | _+1, _+1, 0 => []
  | t+1, n+1, k+1 =>
      rowsFuel t (n+1) k ++
        (if k≤n then (rowsFuel t (n-k) (k+1)).map (fun p => (k+1)::p) else [])

def range27 (k : ℕ) := (rowsFuel 54 (27-k) k).map (fun t => k::t)

def subsetVector (r : List ℕ) : List ℕ :=
  r.foldl (fun ds k => List.zipWith (· + ·) ds (List.replicate k 0 ++ ds)) (1 :: List.replicate 13 0)

def edgeRow (r : List ℕ) : ℤ :=
  let v := subsetVector r
  let c : ℤ := (v[13]?.getD 0 : ℕ)
  let d : ℤ := (v[12]?.getD 0 : ℕ)
  if (27 + r.length) % 2 = 0 then c-d else d-c

def central : List ℕ → ℕ
  | [] => 1
  | k::r => k * (r.count k+1) * central r

def squareRows (r : List ℕ) := r.flatMap (fun j => if j%2 = 0 then [j/2,j/2] else [j])

def weight (r : List ℕ) := Nat.factorial 27 / central r

def stats (r : List ℕ) : ℤ × ℤ × ℤ :=
  let v := edgeRow r
  let w : ℤ := weight r
  let bad : ℤ := if (27+r.length)%2=0 ∧ v < -25194 then 1 else 0
  if r.all (· ≤ 2) then (bad, w*v, 0)
  else (bad, 0, w * |v| * (Nat.sqrt (central (squareRows r)) : ℤ))

end KiwiLean.S0047.Middle27Single
