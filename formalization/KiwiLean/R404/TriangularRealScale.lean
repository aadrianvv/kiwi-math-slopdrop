import KiwiLean.R404.TriangularWindowBound
import Mathlib.Data.Nat.Log

/-! R404 §5 uses real R, then takes the last dyadic radius not exceeding R.
This file transfers the checked dyadic (10) to the manuscript's real
scale with an explicit constant factor. -/

noncomputable section

open MeasureTheory Set Finset
open scoped ENNReal Real

namespace KiwiLean.R404.Triangular

/-- Last dyadic radius index not exceeding R (where R ≥ 1). -/
def lastDyadicIndex (R : ℝ) : ℕ := Nat.log 2 ⌊R⌋₊

theorem lastDyadicIndex_spec {R : ℝ} (hR : 1 ≤ R) :
    (2 : ℝ) ^ lastDyadicIndex R ≤ R ∧ R < 2 * (2 : ℝ) ^ lastDyadicIndex R := by
  have hn : (1:ℕ) ≤ ⌊R⌋₊ := (Nat.le_floor_iff (by positivity)).mpr (by simpa using hR)
  have hlo := Nat.pow_log_le_self 2 (show ⌊R⌋₊ ≠ 0 by omega)
  have hhi := Nat.lt_pow_succ_log_self (by norm_num : 1 < (2 : ℕ)) ⌊R⌋₊
  refine ⟨?_, ?_⟩
  · have hc : (2 : ℝ) ^ lastDyadicIndex R ≤ (⌊R⌋₊ : ℝ) := by exact_mod_cast hlo
    exact hc.trans (Nat.floor_le (by positivity))
  · have hc : R < (2 : ℝ) ^ (lastDyadicIndex R + 1) := by
      exact_mod_cast (Nat.floor_lt (by positivity : 0 ≤ R)).mp hhi
    rwa [pow_succ, mul_comm] at hc

/-- Same conditional Eq. (10) for arbitrary real R ≥ 1, using the
appropriate last dyadic radius and the actual triangular site law.
The window condition is δ R^d ≤ n. -/
theorem triangular_eq10_at_real_radius (p : Set.Icc (0 : ℝ) 1) (j k n : ℕ)
    (hn : 2 ≤ n) {R δ D κ η c s₀ Cmass Cbad S : ℝ}
    (hR : 1 ≤ R) (hδ : 0 < δ) (hvol : δ * (R ^ volumeExponent) ≤ (n : ℝ))
    (hD : 0 ≤ D) (gap : 0 < volumeExponent * D - (armExponent + volumeExponent * (1+j)))
    (hκ : 0 < κ) (hη : 0 < η) (hc : 0 < c)
    (h₁ : 0 ≤ Cmass) (h₂ : 0 ≤ Cbad) (hS : 0 ≤ S) (hk : D * ((j+2 : ℕ) : ℝ) ≤ k)
    (smallInputs : ∀ i ∈ range (lastDyadicIndex R), FiniteReservoirInputs (siteLaw p)
      (radialShell clusterRadius ((2 : ℝ)^i)) clusterVolume ((2 : ℝ)^i)
      armExponent volumeExponent κ η c s₀ Cmass Cbad)
    (moments : ∀ i ∈ range (lastDyadicIndex R), let r := (2 : ℝ)^i
      (∫ ω, truncatedVolume (2*r) ω ^ k ∂siteLaw p) ≤
        S * r ^ (-armExponent) * (r ^ volumeExponent) ^ k)
    (lastInput : CountableReservoirInputs (PhaseIntegralGap κ) (siteLaw p)
      (terminalShell clusterRadius ((2 : ℝ)^(lastDyadicIndex R))) clusterVolume
      ((2 : ℝ)^(lastDyadicIndex R)) armExponent volumeExponent η c s₀ Cmass Cbad) :
    let γ := reservoirRate κ η c
    let E := reservoirPrefactor κ η c s₀ Cmass Cbad
    let U := fourierConstant volumeExponent γ j * E
    let W := fourierConstant volumeExponent γ (j+1) * E
    let β := armExponent + volumeExponent * (1+j)
    |diff j (pointMass p) n| ≤
      (shellConstant j U W S / δ ^ D * (1 - (1 / 2 : ℝ) ^ (volumeExponent * D - β))⁻¹ + U) *
        (2 : ℝ)^β * R ^ (-β) := by
  let β := armExponent + volumeExponent * (1+j)
  let γ := reservoirRate κ η c
  let E := reservoirPrefactor κ η c s₀ Cmass Cbad
  let U := fourierConstant volumeExponent γ j * E
  let W := fourierConstant volumeExponent γ (j+1) * E
  let R₀ := (2 : ℝ)^(lastDyadicIndex R)
  let C₀ := shellConstant j U W S / δ ^ D * (1 - (1/2 : ℝ) ^ (volumeExponent * D - β))⁻¹ + U
  change _ ≤ C₀ * (2 : ℝ)^β * R ^ (-β)
  have hR₀pos : 0 < R₀ := by unfold R₀; positivity
  have hβ : 0 ≤ β := by unfold β armExponent volumeExponent; positivity
  have hspec : R₀ ≤ R ∧ R < 2*R₀ := lastDyadicIndex_spec hR
  have hvol' : δ * R₀ ^ volumeExponent ≤ (n : ℝ) :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR₀pos.le hspec.1
      (by norm_num [volumeExponent])) hδ.le).trans hvol
  have h := triangular_eq10_of_reservoir_inputs p (lastDyadicIndex R) j k n hn hδ hvol'
    hD gap hκ hη hc h₁ h₂ hS hk smallInputs moments lastInput
  have hC₀ : 0 ≤ C₀ := by
    have hγ : 0 < γ := reservoirRate_pos hκ hη hc
    have hE : 0 ≤ E := reservoirPrefactor_nonneg h₁ h₂
    have hU : 0 ≤ U := mul_nonneg (fourierConstant_pos (by norm_num [volumeExponent]) hγ j).le hE
    have hC : 0 ≤ shellConstant j U W S := hU.trans (le_max_left _ _)
    have hq : (1 / 2 : ℝ) ^ (volumeExponent * D - β) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) gap.le
    unfold C₀
    exact add_nonneg (mul_nonneg (div_nonneg hC (by positivity))
      (inv_nonneg.mpr (sub_nonneg.mpr hq))) hU
  refine (show |diff j (pointMass p) n| ≤ C₀ * R₀ ^ (-β) from h).trans ?_
  calc
    _ ≤ C₀ * (R / 2) ^ (-β) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hspec.2]) (neg_nonpos.mpr hβ)) hC₀
    _ = _ := by
      rw [Real.div_rpow (le_trans zero_le_one hR) (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_neg (x := 2) (by norm_num) β, div_inv_eq_mul]
      ring

#print axioms lastDyadicIndex_spec
#print axioms triangular_eq10_at_real_radius

end KiwiLean.R404.Triangular
