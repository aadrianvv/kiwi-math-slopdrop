module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! The normalized-mass interface for the sharp onset induction. -/

@[expose] public section
namespace KiwiLean.AuditA3

/-- Positive degree parts fitted into the available first residue classes. -/
def Split (p d : ℕ) (parts : List ℕ) : Prop :=
  parts.length ≤ p ∧ (∀ a ∈ parts, 0 < a) ∧ parts.sum = d

def splitScore (m : ℕ → ℕ → ℚ) (t : ℕ) (parts : List ℕ) : ℚ :=
  (parts.map fun a => m a (t-a)).sum

/-- The analytic and combinatorial facts used by the induction. The function
`v` is the valuation of the factorial, before shifting the degree by one. -/
structure MassLaws (p : ℕ) (m : ℕ → ℕ → ℚ) (v : ℕ → ℕ) : Prop where
  positive : ∀ ⦃d⦄, 0 < d → ∀ t, 0 < m d t
  antitone : ∀ ⦃d⦄, 0 < d → Antitone (m d)
  saturation : ∀ ⦃d⦄, 0 < d → ∀ t, m d t = 1 ↔ t ≤ v d
  valuation_zero : v 0 = 0
  valuation_mono : Monotone v
  recLower : ∀ ⦃d t : ℕ⦄ ⦃parts : List ℕ⦄, 0 < d → 0 < t → Split p d parts →
    splitScore m t parts / (p : ℚ) ≤ m d t
  recUpper : ∀ ⦃d t : ℕ⦄ ⦃z : ℚ⦄, 0 < d → 0 < t →
    (∀ parts, Split p d parts → splitScore m t parts ≤ z) → m d t ≤ z / (p : ℚ)
  block : ∀ ⦃d t L : ℕ⦄, 0 < d → 0 < L → v (L-1) < t → m d t ≤ (d : ℚ) / L
  product : ∀ ⦃e q k t : ℕ⦄, 0 < e → 0 < q → k ≤ t →
    m e t + (1-m e t)*m q k ≤ m (e+q) k

def EventualPeriod (p : ℕ) (m : ℕ → ℕ → ℚ) (v : ℕ → ℕ) (d : ℕ) : Prop :=
  ∀ k, v (d-1) ≤ k → m d (k+d) = m d k / (p : ℚ)

/-- The only ratio estimate left by the generic induction is for the exceptional
binary split. Its degree-`q` periodicity is supplied by the induction hypothesis. -/
def BinaryBridge (m : ℕ → ℕ → ℚ) (v : ℕ → ℕ) : Prop :=
  ∀ ⦃q e k : ℕ⦄, 0 < q → q < e → e < 2*q → v (e+q-1) ≤ k →
    k+q < v (e-1)+e → EventualPeriod 2 m v q →
    m q (k+e) ≤ (q : ℚ) / ((e : ℚ)+q) * m q k

end KiwiLean.AuditA3
