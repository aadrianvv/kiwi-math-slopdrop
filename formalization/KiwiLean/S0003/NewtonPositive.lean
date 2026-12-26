import KiwiLean.S0003.GaussianKernel
import KiwiLean.S0003.NewtonMixture
import KiwiLean.S0003.NewtonPairLaw

/-! Convexity of Newton energy, including the values +∞. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open scoped RealInnerProductSpace
namespace Newton
open Arrangement
open scoped ENNReal

variable {d : ℕ}

theorem weight_positive (hd : 3 ≤ d) (μ ν : Measure (Space d)) [SFinite μ] [SFinite ν] :
    Positive μ ν (Function.uncurry weight) := by
  have P : 0 < -power d := by
    have H : (3:ℝ) ≤ d := by exact_mod_cast hd
    unfold power
    linarith
  apply positive_cancel μ ν weight_cont.measurable
    (ENNReal.ofReal_pos.mpr (Gamma_pos_of_pos P)).ne' ENNReal.ofReal_ne_top
  rw [show (fun p : Space d × Space d =>
      ENNReal.ofReal (Gamma (-power d)) * Function.uncurry weight p) =
      fun p => ∫⁻ t in Ioi (0:ℝ), gaussianMix d t p from
      funext fun p => (newton_gaussian_mix hd p.1 p.2).symm]
  apply positive_integral μ ν
  · unfold Function.uncurry gaussianMix
    fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact positive_mul μ ν (heat_meas _) (heat_positive μ ν (inv_pos.mpr ht))

lemma cost_eq (μ ν : Measure (Space d)) [SFinite ν] :
    cost μ ν (Function.uncurry weight) = interaction μ ν :=
  lintegral_prod _ (weight_cont.measurable.aemeasurable)

theorem newton_positive (hd : 3 ≤ d) (μ ν : Measure (Space d)) [SFinite μ] [SFinite ν] :
    interaction μ ν + interaction μ ν ≤ energy μ + energy ν := by
  have H := weight_positive hd μ ν
  unfold Positive at H
  simp only [cost_eq] at H
  exact H

end Newton
end KiwiLean.S0003
