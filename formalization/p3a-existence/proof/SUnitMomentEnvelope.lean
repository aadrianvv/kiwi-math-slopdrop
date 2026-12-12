import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace KiwiLean.P3a
open MeasureTheory
open scoped ENNReal

theorem moment_envelope_pointwise (Y Z C : ℝ) (hC : 0≤C) (hY : |Y|≤C) (m : ℕ) :
    |Z|^m ≤ (C+1)^m + |Z|^m*|Z-Y| := by
  by_cases h : |Z|≤C+1
  · have H := pow_le_pow_left₀ (abs_nonneg Z) h m
    exact H.trans (le_add_of_nonneg_right (by positivity))
  · have h' : 1≤|Z-Y| := by
      have H := abs_add_le (Z-Y) Y
      rw [sub_add_cancel] at H
      linarith only [H,hY,lt_of_not_ge h]
    calc
      _ = |Z|^m*1 := (mul_one _).symm
      _ ≤ |Z|^m*|Z-Y| := mul_le_mul_of_nonneg_left h' (by positivity)
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

theorem moment_envelope_probability {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (Y Z : α→ℝ) (C : ℝ) (m : ℕ) (hC : 0≤C)
    (hY : ∀ᵐ x ∂μ, |Y x|≤C)
    (hZ₁ : Integrable (fun x => |Z x|^m) μ)
    (hZ₂ : MemLp (fun x => |Z x|^m) 2 μ) (hDiff : MemLp (fun x => |Z x-Y x|) 2 μ) :
    (∫ x, |Z x|^m ∂μ) ≤ (C+1)^m +
      Real.sqrt (∫ x, |Z x|^(2*m) ∂μ) * Real.sqrt (∫ x, |Z x-Y x|^2 ∂μ) := by
  have H : (∫ x, |Z x|^m * |Z x-Y x| ∂μ) ≤
      Real.sqrt (∫ x, |Z x|^(2*m) ∂μ) * Real.sqrt (∫ x, |Z x-Y x|^2 ∂μ) := by
    have H := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ)
      (p:=2) (q:=2) Real.HolderConjugate.two_two
      (f:=fun x => |Z x|^m) (g:=fun x => |Z x-Y x|)
      (Filter.Eventually.of_forall (fun _ => by positivity))
      (Filter.Eventually.of_forall (fun _ => by positivity)) (by simpa using hZ₂) (by simpa using hDiff)
    simp only [Real.rpow_two] at H
    have hp (x : α) : |Z x|^(2*m) = (|Z x|^m)^(2:ℕ) := by rw [mul_comm 2 m,pow_mul]
    simp_rw [hp]
    simpa only [Real.sqrt_eq_rpow,show (1:ℝ)/2=(2:ℝ)⁻¹ by ring] using H
  have hProd : Integrable (fun x => |Z x|^m * |Z x-Y x|) μ :=
    MemLp.integrable_mul hZ₂ hDiff
  have h₀ : Integrable (fun _ : α => (C+1)^m) μ := integrable_const _
  have HE : (∫ x, |Z x|^m ∂μ) ≤ ∫ x, (C+1)^m + |Z x|^m * |Z x-Y x| ∂μ :=
    integral_mono_ae hZ₁ (h₀.add hProd) (hY.mono (fun x hx => moment_envelope_pointwise _ _ _ hC hx m))
  rw [integral_add h₀ hProd,integral_const,probReal_univ,one_smul] at HE
  exact HE.trans (add_le_add_right H _)

#print axioms moment_envelope_probability
end KiwiLean.P3a
