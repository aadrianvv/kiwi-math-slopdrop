import KiwiLean.R411.RationalStationary

/-! # A rational certificate for comparison on a union of intervals -/

namespace KiwiLean.R411.RationalJets

def valid (n k : ℕ) (A B l y s : ℚ) : Prop :=
  let v := values n y (n-k)
  let c := v.2.1/v.2.2
  let e := v.1-c*v.2.1
  (-1:ℚ) ≤ y ∧ y ≤ 1 ∧ 1 ≤ s ∧ 1+y ≤ s*(1+l) ∧ v.2.1-c*v.2.2 = 0 ∧
  s^k * |e| ≤ amplitude n c * A ∧ s^k * |e| ≤ B * s^n

instance (n k : ℕ) (A B l y s : ℚ) : Decidable (valid n k A B l y s) := by
  unfold valid
  dsimp only
  infer_instance

def covers (n k : ℕ) (A B l : ℚ) : List (ℕ × ℕ) → Bool
  | [] => decide (1 ≤ l)
  | (a,b) :: t =>
    let y := (a:ℚ)/1000
    let s := (b:ℚ)/10000
    decide (valid n k A B l y s) && covers n k A B (1-(1-y)/s) t

end KiwiLean.R411.RationalJets
