import KiwiLean.P6b.StirlingProduct

/-! The Stirling quotient as the exact entropy expression for a mass profile. -/
namespace KiwiLean.P6b
open Finset Filter Real
open scoped Topology BigOperators
noncomputable section

def massPrefactor {I : Type*} [Fintype I] (v : I → ℕ) (n : ℕ) : ℝ :=
  Real.sqrt (2 * (n : ℝ) * Real.pi) ^ (Fintype.card I - 1) *
    (∏ i, Real.sqrt ((v i : ℝ) / n)) *
    Real.exp ((n : ℝ) * ∑ i, ((v i : ℝ) / n) * Real.log ((v i : ℝ) / n))

theorem stirlingModel_ratio_eq_massPrefactor {I : Type*} [Fintype I] [Nonempty I]
    (v : I → ℕ) (n : ℕ) (hn : 0 < n) (hv : ∀ i, 0 < v i)
    (hs : ∑ i, v i = n) :
    (∏ i, stirlingModel (v i)) / stirlingModel n = massPrefactor v n := by
  classical
  rw [stirlingModel_ratio_eq v n hn hs, mass_power_eq_exp v hn hv]
  unfold massPrefactor
  congr 1
  let z := Real.sqrt (2 * (n : ℝ) * Real.pi)
  have hz : z ≠ 0 := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    dsimp [z]
    positivity
  have H (i : I) : Real.sqrt (2 * (v i : ℝ) * Real.pi) =
      z * Real.sqrt ((v i : ℝ)/n) := by
    dsimp [z]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    have hn' : (n : ℝ) ≠ 0 := by positivity
    field_simp
  rw [show (∏ i, Real.sqrt (2 * (v i : ℝ) * Real.pi)) =
    ∏ i, z * Real.sqrt ((v i : ℝ)/n) by
      exact Finset.prod_congr rfl fun i _ ↦ H i]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ]
  change z ^ Fintype.card I * (∏ i, Real.sqrt ((v i : ℝ)/n)) / z = _
  rw [show Fintype.card I = (Fintype.card I-1)+1 by
    have := Fintype.card_pos (α:=I)
    omega, pow_succ]
  field_simp
  simp only [Nat.add_sub_cancel]
  rw [mul_comm]
  dsimp [z]
  rw [show 2 * (n : ℝ) * Real.pi = n * 2 * Real.pi by ring]

#print axioms stirlingModel_ratio_eq_massPrefactor
end
end KiwiLean.P6b
