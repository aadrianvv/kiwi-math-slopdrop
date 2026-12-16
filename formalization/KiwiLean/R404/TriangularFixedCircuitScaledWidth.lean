import KiwiLean.R404.TriangularFisherWidth

/-! Scale bookkeeping for the fixed outer circuit. The moderate
frequency width really fits the strip geometry by choosing the scale
constant small; the high-frequency width is eventually fixed and fits. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical Real ProbabilityTheory

namespace KiwiLean.R404.Triangular

theorem fisherFrequencyUnit_scaled {l : ℕ} (hl : 0 < l) (u : ℝ) :
    fisherFrequencyUnit (u/(l:ℝ)^volumeExponent) =
      |u|^(1/volumeExponent)/(l:ℝ) := by
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  have he : (((l:ℝ)^volumeExponent)^(1/volumeExponent)) = (l:ℝ) := by
    rw [← Real.rpow_mul hl'.le, mul_one_div_cancel volumeExponent_pos.ne', Real.rpow_one]
  rw [fisherFrequencyUnit, abs_div, abs_of_nonneg (Real.rpow_nonneg hl'.le _),
    Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg hl'.le _), he]

theorem fixedCircuit_width_fits_and_scale
    {l t₀ : ℕ} {u u₀ α : ℝ}
    (hu₀ : 0 < u₀) (hα : 0 < α) (ht₀ : 0 < t₀) (hl : 0 < l)
    (hl₀ : 1200*t₀ ≤ l) (hαsmall : 1200*α ≤ u₀^(1/volumeExponent))
    (humin : u₀ ≤ |u|) (hπ : |u| ≤ π*(l:ℝ)^volumeExponent) :
    let θ := u/(l:ℝ)^volumeExponent
    let t := fisherWidth α t₀ θ
    0 < t ∧ 1200*t ≤ l ∧
      |u|^(1/volumeExponent)/(1200*fisherWidthCeiling α t₀) ≤ (l:ℝ)/(1200*(t:ℝ)) := by
  intro θ t
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  have hv : 0 < (l:ℝ)^volumeExponent := Real.rpow_pos_of_pos hl' _
  have hu : u ≠ 0 := by intro he; simp [he] at humin; linarith
  have hθ : θ ≠ 0 := div_ne_zero hu hv.ne'
  have hθπ : |θ| ≤ π := by
    change |u/(l:ℝ)^volumeExponent| ≤ _
    rw [abs_div,abs_of_pos hv,div_le_iff₀ hv]
    exact hπ
  have ht : 0 < t := ht₀.trans_le (fisherWidth_ge_base hθ hα ht₀)
  have he : fisherFrequencyUnit θ = |u|^(1/volumeExponent)/(l:ℝ) :=
    fisherFrequencyUnit_scaled hl _
  have hunit := fisherFrequencyUnit_pos hθ
  refine ⟨ht,?_,?_⟩
  · by_cases hsmall : |θ| ≤ fisherFrequencyCutoff α t₀
    · have hFloor : t = ⌊α/fisherFrequencyUnit θ⌋₊ := by
        change fisherWidth α t₀ θ = _
        rw [fisherWidth, ite_eq_left hsmall]
      have hR : (t:ℝ) ≤ α/fisherFrequencyUnit θ := by
        rw [hFloor]
        exact Nat.floor_le (by positivity)
      have hmul := (le_div_iff₀ hunit).mp hR
      rw [he] at hmul
      have hLower : u₀^(1/volumeExponent) ≤ |u|^(1/volumeExponent) :=
        Real.rpow_le_rpow hu₀.le humin (one_div_nonneg.mpr volumeExponent_pos.le)
      have hx := (div_le_iff₀ hl').mp (show (t:ℝ) * |u|^(1/volumeExponent)/(l:ℝ) ≤ α by
        simpa only [mul_div_assoc] using hmul)
      have H : (1200*(t:ℝ)) * |u|^(1/volumeExponent) ≤
          (l:ℝ) * |u|^(1/volumeExponent) := by
        nlinarith only [hx,mul_le_mul_of_nonneg_right (hαsmall.trans hLower) hl'.le]
      have hU : 0 < |u|^(1/volumeExponent) := Real.rpow_pos_of_pos (hu₀.trans_le humin) _
      exact_mod_cast (le_of_mul_le_mul_right H hU)
    · have hEq : t = t₀ := by
        change fisherWidth α t₀ θ = _
        rw [fisherWidth, ite_eq_right hsmall]
      simpa only [hEq] using hl₀
  · have H := fisherWidth_mul_unit_le_ceiling (t₀ := t₀) hθ hα hθπ
    rw [he] at H
    have H' : (t:ℝ) * |u|^(1/volumeExponent) ≤ (l:ℝ)*fisherWidthCeiling α t₀ := by
      have H'' : (t:ℝ) * |u|^(1/volumeExponent)/(l:ℝ) ≤ fisherWidthCeiling α t₀ := by
        simpa only [t,mul_div_assoc] using H
      exact ((div_le_iff₀ hl').mp H'').trans_eq (mul_comm _ _)
    have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
    have hC := fisherWidthCeiling_pos hα t₀
    exact (div_le_div_iff₀ (by positivity : 0 < 1200*fisherWidthCeiling α t₀)
      (by positivity : 0 < 1200*(t:ℝ))).mpr (by nlinarith [H'])

#print axioms fixedCircuit_width_fits_and_scale
end KiwiLean.R404.Triangular
