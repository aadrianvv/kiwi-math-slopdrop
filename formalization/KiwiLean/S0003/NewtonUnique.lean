import KiwiLean.S0003.HeatFourier
import KiwiLean.S0003.SaturatedKernel
import KiwiLean.S0003.NewtonBall

/-! Strictness of the Newton energy inequality. Equality propagates
through the Gaussian mixture and forces the two measures to have
the same smoothing at a positive time. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open scoped RealInnerProductSpace
namespace Newton
open Arrangement
open scoped ENNReal

variable {d : ℕ} (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]

lemma gaussian_eq {c : ℝ} (cp : 0 < c) (h : Saturated μ ν (heat c)) : μ = ν := by
  have H := saturated_mul μ ν (heat_meas _) (c := ENNReal.ofReal (normalizer d c))
    ENNReal.ofReal_ne_top h
  let K := fun (z : Space d) (p : Space d × Space d) =>
    heat (2*c) (z,p.1) * heat (2*c) (z,p.2)
  have T : (fun p : Space d × Space d => ENNReal.ofReal (normalizer d c) * heat c p) =
      fun p => ∫⁻ z, K z p := funext fun p => (heat_inner cp p.1 p.2).symm
  rw [T] at H
  have m (z : Space d) : Measurable (fun x => heat (2*c) (z,x)) :=
    (heat_meas _).comp (measurable_const.prodMk measurable_id)
  have M : Measurable (Function.uncurry K) := by unfold K heat Function.uncurry; fun_prop
  have S := saturated_integral μ ν volume M
    (Eventually.of_forall fun z => positive_outer μ ν (m z)) H
  exact heat_ext μ ν (by positivity : 0 < 2*c)
    (S.mono fun z ez => saturated_outer μ ν (m z) ez)

theorem weight_eq (hd : 3 ≤ d) (e : Saturated μ ν (Function.uncurry weight)) : μ = ν := by
  have H := saturated_mul μ ν weight_cont.measurable
    (c := ENNReal.ofReal (Gamma (-power d))) ENNReal.ofReal_ne_top e
  rw [show (fun p : Space d × Space d =>
      ENNReal.ofReal (Gamma (-power d)) * Function.uncurry weight p) =
      fun p => ∫⁻ t in Ioi (0:ℝ), gaussianMix d t p from
      funext fun p => (newton_gaussian_mix hd p.1 p.2).symm] at H
  have m : Measurable (Function.uncurry (gaussianMix d)) := by
    unfold Function.uncurry gaussianMix
    fun_prop
  let γ := (volume : Measure ℝ).restrict (Ioi 0)
  have B : ∀ᵐ t ∂γ, Positive μ ν (gaussianMix d t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact positive_mul μ ν (heat_meas _) (heat_positive μ ν (inv_pos.mpr ht))
  have J := saturated_integral μ ν γ m B H
  have _ : NeZero γ := ⟨fun e => by
    have V : γ univ = ∞ := by simp [γ]
    rw [e] at V
    simp at V⟩
  obtain ⟨t,ht,u⟩ := (J.and (ae_restrict_mem measurableSet_Ioi)).exists
  have tp : 0 < t := u
  have P : 0 < t ^ (-(-power d+1)) := rpow_pos_of_pos tp _
  exact gaussian_eq μ ν (inv_pos.mpr tp) (saturated_cancel μ ν (heat_meas _)
    (ENNReal.ofReal_pos.mpr P).ne' ENNReal.ofReal_ne_top ht)

end Newton
end KiwiLean.S0003
