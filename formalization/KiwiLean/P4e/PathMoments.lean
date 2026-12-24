import KiwiLean.P4e.PathGaussian
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Gaussian identities for random continuous paths. Evaluation against a
continuous linear form can be moved through the Bochner integral twice,
so no dual-space representation or differentiation of sample paths is needed. -/
namespace KiwiLean.P4e
open MeasureTheory ProbabilityTheory
open scoped unitInterval
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X Y : Ω → Trajectory} {A B : Ω → ℝ}

private theorem dual_moment (L : StrongDual ℝ Trajectory)
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hA : MemLp A 2 P) (hB : MemLp B 2 P)
    (h : ∀ t, (∫ ω, A ω * X ω t ∂P) = ∫ ω, B ω * Y ω t ∂P) :
    (∫ ω, A ω * L (X ω) ∂P) = ∫ ω, B ω * L (Y ω) ∂P := by
  have ha : Integrable (fun ω ↦ A ω • X ω) P := memLp_one_iff_integrable.mp (hA.smul hX)
  have hb : Integrable (fun ω ↦ B ω • Y ω) P := memLp_one_iff_integrable.mp (hB.smul hY)
  have he : (∫ ω, A ω • X ω ∂P) = ∫ ω, B ω • Y ω ∂P := by
    ext t
    rw [ContinuousMap.integral_apply ha, ContinuousMap.integral_apply hb]
    exact h t
  simpa only [map_smul, smul_eq_mul] using
    (L.integral_comp_comm ha).trans ((congrArg L he).trans (L.integral_comp_comm hb).symm)

/-- Point evaluations determine a Gaussian path law. -/
theorem gaussian_paths_eq (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P)
    (h1 : ∀ t, (∫ ω, X ω t ∂P) = ∫ ω, Y ω t ∂P)
    (h2 : ∀ s t, (∫ ω, X ω s * X ω t ∂P) = ∫ ω, Y ω s * Y ω t ∂P) :
    P.map X = P.map Y := by
  have := hX.isProbabilityMeasure
  apply Measure.ext_of_charFunDual
  funext L
  have hm : (∫ ω, X ω ∂P) = ∫ ω, Y ω ∂P := by
    ext t
    rw [ContinuousMap.integral_apply hX.integrable, ContinuousMap.integral_apply hY.integrable]
    exact h1 t
  have hx := (hX.map_fun L).memLp_two
  have hy := (hY.map_fun L).memLp_two
  have hL : (∫ ω, L (X ω) * L (X ω) ∂P) = ∫ ω, L (Y ω) * L (Y ω) ∂P := by
    apply dual_moment L hX.memLp_two hY.memLp_two hx hy
    intro s
    simpa only [ContinuousMap.evalCLM_apply, mul_comm] using dual_moment L hX.memLp_two hY.memLp_two
      (hX.map_fun (ContinuousMap.evalCLM ℝ s)).memLp_two
      (hY.map_fun (ContinuousMap.evalCLM ℝ s)).memLp_two (h2 s)
  rw [hX.charFunDual_map_eq_fun, hY.charFunDual_map_eq_fun,
    variance_eq_sub hx, variance_eq_sub hy, L.integral_comp_comm hX.integrable,
    L.integral_comp_comm hY.integrable, hm]
  simp only [Pi.pow_apply, pow_two, hL]

/-- Joint Gaussianity and zero correlations with every evaluation imply
independence from the entire residual path. -/
theorem independent_residual (h : HasGaussianLaw (fun ω ↦ (A ω, X ω)) P)
    (h0 : (∫ ω, A ω ∂P) = 0)
    (h1 : ∀ t, (∫ ω, A ω * X ω t ∂P) = 0) : IndepFun A X P := by
  have := h.isProbabilityMeasure
  have ha := h.fst.memLp_two
  have hx := h.snd.memLp_two
  have hai : Integrable (fun ω ↦ A ω • X ω) P := memLp_one_iff_integrable.mp (ha.smul hx)
  have hz : (∫ ω, A ω • X ω ∂P) = 0 := by
    ext t
    rw [ContinuousMap.integral_apply hai]
    exact h1 t
  apply h.indepFun_of_covariance_strongDual
  intro F L
  have hL : (∫ ω, A ω * L (X ω) ∂P) = 0 := by
    simpa only [map_smul, smul_eq_mul, hz, map_zero] using L.integral_comp_comm hai
  have hf : F ∘ A = fun ω ↦ F 1 * A ω := by
    funext ω
    simpa [mul_comm] using F.map_smul (A ω) (1:ℝ)
  rw [covariance_eq_sub (h.fst.map F).memLp_two (h.snd.map L).memLp_two]
  rw [hf]
  simp only [Function.comp_def, Pi.mul_apply, mul_assoc, integral_const_mul, hL, h0,
    mul_zero, zero_mul, sub_zero]

#print axioms gaussian_paths_eq
#print axioms independent_residual
end
end KiwiLean.P4e
