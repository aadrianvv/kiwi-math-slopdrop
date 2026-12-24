module

public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section

/-!
# Width loss over the actual visited ranks

The multiplicative scale updates use a rank at most once. A finite set
of visited positive ranks records the exact product, and Harmonic.Bounds
proves the uniform logarithmic budget in equation (13).
-/

namespace KiwiLean.R189.PeelRadiusBudget

open scoped BigOperators

noncomputable section

def scaleAt (n : ℕ) (visited : Finset ℕ) : ℝ :=
  (1 / ((n : ℝ)+1)^2) * Real.exp (-(100 * ∑ h ∈ visited, (h : ℝ)⁻¹))

theorem scaleAt_empty (n : ℕ) : scaleAt n ∅ = 1 / ((n : ℝ)+1)^2 := by
  simp [scaleAt]

theorem scaleAt_insert {n h : ℕ} {visited : Finset ℕ} (fresh : h ∉ visited) :
    scaleAt n (insert h visited) = scaleAt n visited * Real.exp (-(100/(h : ℝ))) := by
  classical
  rw [scaleAt, scaleAt, Finset.sum_insert fresh]
  have rearrange : -(100*((h : ℝ)⁻¹ + ∑ x ∈ visited, (x : ℝ)⁻¹)) =
      -(100*∑ x ∈ visited, (x : ℝ)⁻¹) + -(100/(h : ℝ)) := by
    rw [div_eq_mul_inv]
    ring
  rw [rearrange, Real.exp_add, mul_assoc]

theorem visited_harmonic_le {n : ℕ} (positive : 0 < n) {visited : Finset ℕ}
    (admissible : visited ⊆ Finset.Icc 1 n) :
    ∑ h ∈ visited, (h : ℝ)⁻¹ ≤ 1 + Real.log ((n : ℝ)+1) := by
  have monotone : (∑ h ∈ visited, (h : ℝ)⁻¹) ≤ ∑ h ∈ Finset.Icc 1 n, (h : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg admissible
      (fun h _ _ => inv_nonneg.mpr (Nat.cast_nonneg h))
  have eq : (∑ h ∈ Finset.Icc 1 n, (h : ℝ)⁻¹) = (harmonic n : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  rw [eq] at monotone
  have n0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast positive
  have logs := Real.log_le_log n0 (show (n : ℝ) ≤ (n : ℝ)+1 by linarith)
  exact monotone.trans ((harmonic_le_one_add_log n).trans (by linarith only [logs]))

theorem scaleAt_uniform_lower {n : ℕ} (positive : 0 < n) {visited : Finset ℕ}
    (admissible : visited ⊆ Finset.Icc 1 n) :
    Real.exp (-100) / ((n : ℝ)+1)^102 ≤ scaleAt n visited := by
  have n1 : (0:ℝ) < (n:ℝ)+1 := by positivity
  have logs := visited_harmonic_le positive admissible
  have small : -100 + -(100 * Real.log ((n : ℝ)+1)) ≤
      -(100 * ∑ h ∈ visited, (h : ℝ)⁻¹) := by linarith
  have expSmall := Real.exp_le_exp.mpr small
  have expPower : Real.exp (-(100 * Real.log ((n:ℝ)+1))) =
      (((n:ℝ)+1)^100)⁻¹ := by
    rw [Real.exp_neg]
    congr 1
    calc
      _ = Real.exp (Real.log ((n:ℝ)+1)) ^ 100 := by
        simpa using Real.exp_nat_mul (Real.log ((n:ℝ)+1)) 100
      _ = _ := by rw [Real.exp_log n1]
  rw [Real.exp_add, expPower] at expSmall
  have multiplied := mul_le_mul_of_nonneg_left expSmall
    (show 0 ≤ 1 / ((n : ℝ)+1)^2 by positivity)
  have rearrange : (1 / ((n : ℝ)+1)^2) *
      (Real.exp (-100) * (((n : ℝ)+1)^100)⁻¹) =
      Real.exp (-100) / ((n : ℝ)+1)^102 := by
    rw [show (102:ℕ) = 2+100 by decide, pow_add]
    field_simp
  rw [rearrange] at multiplied
  exact multiplied

end

end KiwiLean.R189.PeelRadiusBudget
