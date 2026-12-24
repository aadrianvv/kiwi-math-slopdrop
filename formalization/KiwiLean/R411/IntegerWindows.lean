import Mathlib.Data.Fin.Fin2

/-! # Integer verification of the rational stationary windows

The three entries are consecutive derivatives multiplied by a common
positive factor. Each step absorbs the denominators of the Chebyshev
differential equation and of the evaluation point.
-/
namespace KiwiLean.R411.RationalJets

def packet (n a : ℕ) : ℕ → ℤ × ℤ × ℤ
  | 0 => (1,0,0)
  | m+1 =>
    let k := n-(m+1)
    let w := ((n^2-k^2)*1000000 : ℕ)
    let e := packet n a m
    (((2*k+1)*1000*a:ℕ)*e.1 - (1000000-(a:ℤ)^2)*e.2.1, w*e.1,w*e.2.1)

def rowOK (n k a b : ℕ) : Prop :=
  let v := packet n a (n-k)
  let d := (packet n 1000 (n-k)).1
  let f := v.2.1
  let h := v.2.2
  let z := (h*(v.1*h - f*f)).natAbs
  let amp := (max (h*h) (h*f*n)).toNat
  h ≠ 0 ∧ b^k*z*n*(n-1+k) ≤ 10000^k*d.toNat*amp*(n-1)*(n-k) ∧
  10000^(n-k)*z ≤ b^(n-k)*d.toNat*(h*h).toNat

instance (n k a b : ℕ) : Decidable (rowOK n k a b) := by
  unfold rowOK
  dsimp only
  infer_instance

def gridOK (n k p q : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (q ≤ p)
  | (a,b) :: t =>
    decide (a ≤ 1000 ∧ 10000 ≤ b ∧ (1000+a)*10*q ≤ b*(q+p) ∧ rowOK n k a b) &&
      gridOK n k (b-(1000-a)*10) b t

end KiwiLean.R411.RationalJets
