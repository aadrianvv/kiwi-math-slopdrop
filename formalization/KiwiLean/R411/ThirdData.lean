import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fin.Fin2
import Mathlib.Tactic.NormNum

/-! # Exact comparisons for the third-last order below n = 100

All distances and knots are specified in thousandths. Each term of
the barrier sum is rounded up to the nearest thousandth.
-/
namespace KiwiLean.R411.Third

def width (n : ℕ) := if n = 17 then 418 else if n ≤ 19 then 420 else if n ≤ 23 then 425 else if n ≤ 27 then 432 else 440
def reach (n : ℕ) := if n = 17 then 327 else if n ≤ 19 then 340 else if n ≤ 23 then 365 else if n ≤ 27 then 400 else 425
def knot (n : ℕ) :=
  if n = 17 then 652 else if n ≤ 18 then 641 else if n ≤ 19 then 635 else if n ≤ 23 then 614 else
  if n ≤ 27 then 599 else if n ≤ 39 then 572 else if n ≤ 59 then 550 else 532

def cost (n i : ℕ) :=
  1000000*n^2 / (300*n^2 + min (width n*n^2) (4400*i^2)) + 1

def total (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => total n m + cost n m

def interior (x v : ℚ) : ℚ :=
  1/(8*x*(x-1)*(x-2)) + (1/(2*x)+0.173+1/3)/(4*(x-2)) +
    v*(1/(4*x*(x-1))+1/(4*(x-1)))/2 + v^3/12

def valid (n : ℕ) : Prop :=
  let b := (width n : ℚ)/1000
  let d := (reach n : ℚ)/1000
  let u := (knot n : ℚ)/1000
  let x := (n : ℚ)
  0 < d ∧ d < b ∧ b ≤ 7/15 ∧ x*(2*b)^(n-1) < 1 ∧
  (0.3+d/2)*(total n n/1000:ℚ) < x-3 ∧
  8*(2*b)^(n-3) < 1-(1-d/b)^3 ∧
  0 < u ∧ 0.73/x*(2*u)^n ≤ 4 ∧
  interior x (1-d) ≤ (2-(1+0.73/x)^3)*u^3/6

instance (n : ℕ) : Decidable (valid n) := by unfold valid; dsimp; infer_instance

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem all_valid : ∀ i : Fin 83, valid (17+i.val) := by decide +kernel

#print axioms all_valid
end KiwiLean.R411.Third
