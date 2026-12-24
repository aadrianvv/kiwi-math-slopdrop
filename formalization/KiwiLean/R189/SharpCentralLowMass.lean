import KiwiLean.R189.SharpCentralScore
import KiwiLean.R189.WindingCentralLowEnergy

/-!
# R189 small peels: sum the sharp central low energies

In SMALL-PEELS.md §1.4, lines 217–239, the mass-two hypothesis controls
the low-energy vectors at the original width. The origin is kept at
weight one, and every other actual low-energy vector acquires the
common factor 2^(-2.95/H). The finite spectrum is inherited from the
earlier geometric discreteness result, not assumed.
-/

noncomputable section

open MeasureTheory Module
open KiwiLean.R189.SharpCentralScore KiwiLean.R189.WindingCentralReduction
open KiwiLean.R189.WindingCentralHighEnergy KiwiLean.R189.WindingCentralLowEnergy
open KiwiLean.R189.GaussianMoment KiwiLean.R189.LatticeGaussianPoisson

namespace KiwiLean.R189.SharpCentralLowMass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The exact low-energy part of the *sharp* central kernel, with heat
scale e^(4/H), not the old e^(200/H) scale. -/
def sharpCentralLowKernel (L : Submodule ℤ E) (σ u : ℝ) : ℝ :=
  ∑' z : LowEnergyPoint L σ, tiltedKernel (Module.finrank ℝ E : ℝ)
    (Real.exp (4 / (Module.finrank ℝ E : ℝ)) * centralEnergy σ (z.1 : E)) u

theorem sharpCentralLow_integral_le (L : Submodule ℤ E) [DiscreteTopology L] {σ : ℝ}
    (σPositive : 0 < σ) (hLarge : 8192 ≤ Module.finrank ℝ E) (massL : theta L σ 0 ≤ 2) :
    IntervalIntegrable (sharpCentralLowKernel L σ) volume (-1) 1 ∧
      Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * Real.pi)) *
          (∫ u : ℝ in (-1 : ℝ)..1, sharpCentralLowKernel L σ u) ≤
        Real.sqrt ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2)) *
          (1 + (2 : ℝ) ^ (-(59 / 20 : ℝ) / (Module.finrank ℝ E : ℝ))) := by
  classical
  let H : ℝ := Module.finrank ℝ E
  have hLarge' : (8192 : ℝ) ≤ H := by
    change (8192 : ℝ) ≤ (Module.finrank ℝ E : ℝ)
    exact_mod_cast hLarge
  have hPos : 0 < H := by linarith only [hLarge']
  let radius := Real.sqrt (H / (2 * Real.pi))
  let scale := Real.sqrt (H / (H - 2))
  let d := (2 : ℝ) ^ (-(59 / 20 : ℝ) / H)
  have dNonnegative : 0 ≤ d := Real.rpow_nonneg (by norm_num) _
  let term : LowEnergyPoint L σ → ℝ → ℝ := fun z =>
    tiltedKernel H (Real.exp (4 / H) * centralEnergy σ (z.1 : E))
  let w : LowEnergyPoint L σ → ℝ := fun z => gaussianWeight σ (z.1 : E)
  have termContinuous (z : LowEnergyPoint L σ) : Continuous (term z) :=
    tiltedKernel_continuous H _
  let _ : Fintype (LowEnergyPoint L σ) := @Fintype.ofFinite _ (lowEnergyPoints_finite L σPositive)
  have finiteKernel : sharpCentralLowKernel L σ = fun u => ∑ z : LowEnergyPoint L σ, term z u := by
    funext u
    unfold sharpCentralLowKernel
    rw [tsum_fintype]
  have integrable : IntervalIntegrable (sharpCentralLowKernel L σ) volume (-1) 1 := by
    rw [finiteKernel]
    exact (continuous_finsetSum _ fun z _ => termContinuous z).intervalIntegrable _ _
  refine ⟨integrable, ?_⟩
  let z0 : LowEnergyPoint L σ := ⟨0, by
    change centralEnergy σ ((0 : L) : E) ≤ (2 / 5 : ℝ) * H
    calc
      _ = 0 := by simp [centralEnergy]
      _ ≤ _ := mul_nonneg (by norm_num) hPos.le⟩
  have energyZero : centralEnergy σ (z0.1 : E) = 0 := by simp [z0, centralEnergy]
  have weightZero : w z0 = 1 := by simp [w, z0, gaussianWeight]
  let embed : LowEnergyPoint L σ ↪ L := ⟨Subtype.val, Subtype.val_injective⟩
  have weightsLe : (∑ z : LowEnergyPoint L σ, w z) ≤ 2 := by
    have included := (summable_gaussianWeight L σPositive).sum_le_tsum
      (Finset.univ.map embed) (fun z _ => Real.exp_nonneg _)
    rw [Finset.sum_map] at included
    change (∑ z : LowEnergyPoint L σ, w z) ≤
      ∑' z : L, gaussianWeight σ (z : E) at included
    rw [← theta_eq_tsum_weight L σ] at included
    exact included.trans massL
  let pay : LowEnergyPoint L σ → ℝ := fun z => if z = z0 then 1 - d else 0
  have paySum : (∑ z : LowEnergyPoint L σ, pay z) = 1 - d := by simp [pay]
  have pointBound (z : LowEnergyPoint L σ) :
      radius * (∫ u : ℝ in (-1 : ℝ)..1, term z u) ≤ scale * (d * w z + pay z) := by
    have energyNonnegative : 0 ≤ centralEnergy σ (z.1 : E) := by unfold centralEnergy; positivity
    have termBound := sharp_low_energy_term hLarge' energyNonnegative z.property
    change radius * (∫ u : ℝ in (-1 : ℝ)..1, term z u) ≤
      scale * (Real.exp (-centralEnergy σ (z.1 : E)) *
        Real.exp (rankScore (centralEnergy σ (z.1 : E) / H))) at termBound
    by_cases atZero : z = z0
    · subst z
      rw [energyZero] at termBound
      simp only [neg_zero, Real.exp_zero, zero_div, rankScore, mul_zero, sub_zero,
        Real.log_one, mul_one] at termBound
      simp only [weightZero, pay, ite_eq_left (rfl : z0 = z0), mul_one, add_sub_cancel]
      exact termBound
    · have zNonzero : z.1 ≠ 0 := fun hz => atZero (Subtype.ext hz)
      have floor := nonzero_energy_least L σPositive massL z.1 zNonzero
      have scoreLe := rankScore_le_nonzero_energy hLarge' floor z.property
      have discount : Real.exp (rankScore (centralEnergy σ (z.1 : E) / H)) ≤ d := by
        unfold d
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact Real.exp_le_exp.mpr (scoreLe.trans_eq (by ring))
      rw [exp_neg_energy_eq_weight] at termBound
      change radius * (∫ u : ℝ in (-1 : ℝ)..1, term z u) ≤
        scale * (w z * Real.exp (rankScore (centralEnergy σ (z.1 : E) / H))) at termBound
      have wNonneg : 0 ≤ w z := Real.exp_nonneg _
      simp only [pay, ite_eq_right atZero, add_zero, mul_comm d]
      exact termBound.trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left discount wNonneg)
          (Real.sqrt_nonneg _))
  change radius * (∫ u : ℝ in (-1 : ℝ)..1, sharpCentralLowKernel L σ u) ≤ scale * (1 + d)
  rw [finiteKernel, intervalIntegral.integral_finsetSum (fun z _ => (termContinuous z).intervalIntegrable _ _),
    Finset.mul_sum]
  calc
    _ ≤ ∑ z : LowEnergyPoint L σ, scale * (d * w z + pay z) :=
      Finset.sum_le_sum fun z _ => pointBound z
    _ = scale * (d * (∑ z : LowEnergyPoint L σ, w z) + (1 - d)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, paySum]
    _ ≤ scale * (d * 2 + (1 - d)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left weightsLe dNonnegative) le_rfl) (Real.sqrt_nonneg _)
    _ = _ := by ring

end KiwiLean.R189.SharpCentralLowMass
