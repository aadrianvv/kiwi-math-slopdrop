import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
/-! # Exact lift separation for boundary banks at a mesh shoulder -/
namespace KiwiLean.R404.RingTransfer
open Set Real

theorem bank_interior {a b t u r : ℝ} (_rp : 0 < r) (a0 : 0 ≤ a)
    (bT : b ≤ 2*π) (lt : a+8*r < t) (gt : t < b-8*r)
    (up : 0 < u) (uT : u ≤ 2*π)
    (noWrap : |u-t| ≤ 2*π-8*r → |u-t| ≤ 8*r/4) : u ∈ Ioo a b := by
  have br : |u-t| ≤ 2*π-8*r := by
    rw [abs_le]
    constructor <;> linarith only [a0,bT,lt,gt,up,uT]
  obtain ⟨l,h⟩ := abs_le.mp (noWrap br)
  constructor <;> linarith only [lt,gt,l,h,_rp]

#print axioms bank_interior
end KiwiLean.R404.RingTransfer

