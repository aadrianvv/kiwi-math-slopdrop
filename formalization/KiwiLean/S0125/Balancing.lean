module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace KiwiLean.S0125

noncomputable section

def balancingU (q : ℤ) : ℤ := -(1 + 3 * q + 7 * q ^ 2)

def balancingV (q : ℤ) : ℤ := q * (15 - 14 * q)

def balancingW (q : ℤ) : ℤ := 2 * (q - 1) * (15 - 14 * q)

def balancingCountOne (q : ℤ) : ℤ :=
  15 * balancingU q - 11 * balancingV q + 2 * balancingW q

def balancingCountTwo (q : ℤ) : ℤ :=
  10 * balancingU q - 9 * balancingV q + 2 * balancingW q

def balancingCountThree (q : ℤ) : ℤ :=
  -6 * balancingU q + 5 * balancingV q - balancingW q

def affineA (q : ℤ) : ℤ := (2 * q - 1) * (q - 1)

theorem balancing_determinant :
    1 * (3 * 25 - 10 * 9) - 1 * (2 * 25 - 10 * 4) +
      4 * (2 * 9 - 3 * 4) = -1 := by
  norm_num

theorem balancing_aggregates (q : ℤ) :
    balancingCountOne q + balancingCountTwo q + 4 * balancingCountThree q =
        balancingU q ∧
      2 * balancingCountOne q + 3 * balancingCountTwo q +
        10 * balancingCountThree q = balancingV q ∧
      4 * balancingCountOne q + 9 * balancingCountTwo q +
        25 * balancingCountThree q = balancingW q := by
  unfold balancingCountOne balancingCountTwo balancingCountThree
  refine ⟨by ring, by ring, by ring⟩

theorem balancing_target (q : ℤ) :
    affineA q * balancingU q - q ^ 2 * balancingV q = -1 ∧
      2 * (q - 1) * balancingV q - q * balancingW q = 0 := by
  unfold affineA balancingU balancingV balancingW
  refine ⟨by ring, by ring⟩

end

end KiwiLean.S0125
