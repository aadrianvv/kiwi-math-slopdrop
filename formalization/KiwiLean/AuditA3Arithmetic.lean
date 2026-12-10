module

public import KiwiLean.AuditA3Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Arithmetic bridges for the sharp onset theorem. -/

@[expose] public section
namespace KiwiLean.AuditA3

@[simp] theorem vpFact_zero (p : ℕ) : vpFact p 0 = 0 := by
  simp [vpFact]

/-- The p-adic valuation of the factorial grows with its argument. -/
theorem vpFact_mono {p : ℕ} (hp : p.Prime) : Monotone (vpFact p) := by
  intro m n hmn
  unfold vpFact
  apply (padicValNat_dvd_iff_le_of_ne_one hp.ne_one (Nat.factorial_ne_zero n)).mp
  exact pow_padicValNat_dvd.trans (Nat.factorial_dvd_factorial hmn)

/-- The normalized-mass period is exactly the root-count period at the same
degree and precision. -/
theorem mass_period_iff {p d k : ℕ} (hp : 0 < p) (hd : 0 < d) :
    mass p d (k+d) = mass p d k / p ↔
      maxRoots p d (k+d) = p^(d-1)*maxRoots p d k := by
  have hpd : (p : ℚ)^d = p * (p : ℚ)^(d-1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
  have hden : (p : ℚ)^k * p ≠ 0 := by positivity
  have hden' : ((p : ℚ)^k * p) * (p : ℚ)^(d-1) ≠ 0 := by positivity
  unfold mass
  rw [div_div, pow_add, hpd, ← mul_assoc, div_eq_div_iff hden' hden]
  rw [show (maxRoots p d k : ℚ) * ((p : ℚ)^k * p * (p : ℚ)^(d-1)) =
      (p : ℚ)^(d-1) * (maxRoots p d k : ℚ) * ((p : ℚ)^k * p) by ring,
    mul_left_inj' hden]
  norm_cast

#print axioms vpFact_zero
#print axioms vpFact_mono
#print axioms mass_period_iff

end KiwiLean.AuditA3
