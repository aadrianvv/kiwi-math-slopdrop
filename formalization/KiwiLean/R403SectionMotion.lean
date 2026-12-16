import KiwiLean.R403Stable

/-!
# R403 Part II §3: strong continuity of fibre actions on tangent sections
-/

open Filter MeasureTheory SchwartzMap FourierTransform TopologicalSpace Set Topology
open scoped ENNReal ComplexConjugate ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Cotlar
open Trace
variable {E H L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]

structure Motion (U : E → H →L[ℂ] H) : Prop where
  zero : U 0 = 1
  add : ∀ s t, U (s+t) = U s * U t
  norm : ∀ t x, ‖U t x‖ = ‖x‖
  cont : ∀ x, Continuous fun t ↦ U t x

namespace Motion
variable {U : E → H →L[ℂ] H} (h : Motion U)

include h
omit [InnerProductSpace ℝ E] in
lemma joint : Continuous (fun z : E × H ↦ U z.1 z.2) := by
  apply continuous_prod_of_continuous_lipschitzWith' _ 1 _ h.cont
  intro t
  let T : H →ₗᵢ[ℂ] H := ⟨(U t).toLinearMap, h.norm t⟩
  exact T.isometry.lipschitzWith

omit [InnerProductSpace ℝ E] in
lemma adj [CompleteSpace H] (t : E) : ContinuousLinearMap.adjoint (U t) = U (-t) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  let T : H →ₗᵢ[ℂ] H := ⟨(U t).toLinearMap, h.norm t⟩
  rw [ContinuousLinearMap.adjoint_inner_left, ← T.inner_map_map (U (-t) x) y]
  change ⟪x,U t y⟫ = ⟪U t (U (-t) x), U t y⟫
  rw [← mul_apply_eq_comp, ← h.add, add_neg_cancel,h.zero,one_apply_eq_self]

lemma direction (v : E) : Flow (fun t : ℝ ↦ U (t • v)) := by
  refine ⟨by rw [zero_smul,h.zero],fun t z ↦ ?_,fun _ ↦ h.norm _,fun x ↦ ?_⟩
  · rw [add_smul,h.add]
  · exact (h.cont x).comp (by fun_prop : Continuous (fun t : ℝ ↦ t • v))

lemma modulated (v : E) (c : ℝ) :
    Flow (fun t : ℝ ↦ tone c t • U (t • v)) := by
  have hh := h.direction v
  refine ⟨?_,?_,?_,?_⟩
  · simp [tone,h.zero]
  · intro s t
    rw [add_smul,h.add]
    have he : tone c (s+t) = tone c s * tone c t := by
      simp only [tone,Complex.ofReal_add,add_mul,Complex.exp_add]
    rw [he,smul_mul_assoc,mul_smul_comm,smul_smul]
  · intro t x
    rw [smul_apply,norm_smul,norm_tone,one_mul,h.norm]
  · intro x
    simp only [smul_apply]
    exact (show Continuous (tone c) by unfold tone; fun_prop).smul (hh.cont x)

omit [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L] in
lemma twisted (l : L →L[ℝ] E) (s : L) : Motion (fun y ↦ twistedTranslation l U y s) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [twistedTranslation,h.zero]
  · intro y z
    simp only [twistedTranslation,inner_add_right,Complex.ofReal_add,add_mul,Complex.exp_add,
      h.add,smul_mul_assoc,mul_smul_comm,smul_smul]
    rw [mul_comm (Complex.exp _)]
  · intro y x
    simp [twistedTranslation,norm_smul,h.norm]
  · intro x
    simp only [twistedTranslation,smul_apply]
    exact (show Continuous (fun y ↦ Complex.exp (↑(inner ℝ (l s) y) * Complex.I)) by
      fun_prop).smul (h.cont x)

end Motion

lemma section_square (x : Sections L H) : (∫ s, ‖x s‖ ^ 2) = ‖x‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) x x)]
  simp only [inner_self_eq_norm_sq]

omit [InnerProductSpace ℝ E] in
theorem section_motion {Y : E → EndSec L H} {U : E → L → H →L[ℂ] H}
    (hu : ∀ s, Motion (fun y ↦ U y s)) (hy : ∀ y, Acts (Y y) (U y)) :
    Motion Y := by
  have hn (y : E) (f : Sections L H) : ∀ᵐ s, ‖Y y f s‖ = ‖f s‖ := by
    filter_upwards [hy y f] with s he
    rw [he,(hu s).norm]
  refine ⟨?_,?_,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    filter_upwards [hy 0 f] with s he
    rw [he, (hu s).zero, one_apply_eq_self, one_apply_eq_self]
  · intro y z
    apply ContinuousLinearMap.ext
    intro f
    rw [mul_apply_eq_comp]
    apply Lp.ext
    filter_upwards [hy (y+z) f,hy y (Y z f),hy z f] with s h₁ h₂ h₃
    rw [h₁,h₂,h₃,(hu s).add,mul_apply_eq_comp]
  · intro y f
    exact le_antisymm (Lp.norm_le_norm_of_ae_le ((hn y f).mono fun _ he ↦ he.le))
      (Lp.norm_le_norm_of_ae_le ((hn y f).mono fun _ he ↦ he.ge))
  · intro f
    apply continuous_iff_continuousAt.mpr
    intro y
    apply tendsto_iff_seq_tendsto.mpr
    intro z hz
    let d (n : ℕ) (s : L) := ‖(Y (z n) f - Y y f) s‖ ^ 2
    have he (n : ℕ) : ∀ᵐ s, d n s = ‖U (z n) s (f s) - U y s (f s)‖ ^ 2 := by
      filter_upwards [Lp.coeFn_sub (Y (z n) f) (Y y f),hy (z n) f,hy y f] with s h₁ h₂ h₃
      simp only [d,h₁,Pi.sub_apply,h₂,h₃]
    have ht : Tendsto (fun n ↦ ∫ s, d n s) atTop (𝓝 (∫ _ : L, (0:ℝ))) := by
      apply tendsto_integral_of_dominated_convergence (fun s ↦ 4 * ‖f s‖^2)
      · exact fun n ↦ ((Lp.stronglyMeasurable (Y (z n) f - Y y f)).norm.measurable.pow_const 2).aestronglyMeasurable
      · exact ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp
          (Lp.memLp _)).const_mul _
      · intro n
        filter_upwards [he n] with s hs
        rw [hs, Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        have hh := norm_sub_le (U (z n) s (f s)) (U y s (f s))
        rw [(hu s).norm, (hu s).norm] at hh
        exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans (by ring_nf; exact le_rfl)
      · filter_upwards [ae_all_iff.mpr he] with s hs
        simp_rw [hs]
        have hh := (((hu s).cont (f s)).tendsto y).comp hz
        simpa only [Function.comp_apply,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] using
          ((hh.sub_const (U y s (f s))).norm.pow 2)
    simp only [d,section_square,integral_zero] at ht
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [Function.comp_apply,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using ht.sqrt

#print axioms section_motion
end KiwiLean.R403.Cotlar
