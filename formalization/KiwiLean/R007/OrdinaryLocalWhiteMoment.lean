import KiwiLean.R007.RawLocalConditionalMoments
import KiwiLean.R007.LogDyadicCells

/-! A localized first moment under the retained wall, in terms of
the exact white energy before retention. The constant is independent
of both the position of the interval and the observation grid. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace

theorem retained_local_white_moment {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T a b : ℝ}, 1 ≤ T → 0 ≤ a → a ≤ b → b ≤ T → b ≤ a+1 →
    ∀ {ι : Type} [Countable ι] (t h : ι → ℝ) (u : Driving),
      (∀ i, t i ∈ Icc 0 T) → (∀ i, 0 ≤ h i) → sheetSupported (Ioc a b) u →
      let A := {z | ∀ i, J (interior T (t i)) z ≤ h i}
      (∫ z, |J u z| ∂P.restrict A) ≤ P.real A * C * ‖u‖ := by
  obtain ⟨K,kf,bound⟩ := actual_raw_local_moments law
  refine ⟨K.toReal,ENNReal.toReal_nonneg,?_⟩
  intro T a b time a0 ab bt narrow ι _ t h u times levels support A
  let L := sheetRead J (packetArgs t (fun _ : Unit => u) a b)
  let F := fun x : (Unit ⊕ (ι ⊕ Bool)) → ℝ => ENNReal.ofReal |x (.inl ())|
  have lm : Measurable L := Measurable.of_eval (fun _ => eval_meas J _)
  have fm : Measurable F := ENNReal.measurable_ofReal.comp
    (continuous_abs.measurable.comp (measurable_pi_apply _))
  have H := bound time a0 ab bt narrow t h (fun _ : Unit => u) times levels (fun _ => support) F fm
  change (∫⁻ z, F z ∂(P.restrict A).map L) ≤ P A * K *
    ((∫⁻ z, F z ^ (2 : ℝ) ∂P.map L) ^ (1 / (2 : ℝ))) at H
  rw [lintegral_map fm lm,lintegral_map (fm.pow_const _) lm] at H
  have sqr (z : Ω) : F (L z) ^ (2 : ℝ) = ENNReal.ofReal ((J u z)^2) := by
    change (ENNReal.ofReal |J u z|) ^ (2 : ℝ) = _
    rw [ENNReal.rpow_ofNat,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]
  simp_rw [sqr] at H
  have I : Integrable (fun z => |J u z|) (P.restrict A) :=
    ((Lp.memLp (J u)).integrable (by norm_num)).abs.restrict
  have norm : (∫ z, (J u z)^2 ∂P) = ‖u‖^2 := by
    rw [← J.norm_map u,← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [Real.inner_apply,sq]
  change (∫⁻ z, ENNReal.ofReal |J u z| ∂P.restrict A) ≤ _ at H
  rw [← ofReal_integral_eq_lintegral_ofReal I (ae_of_all _ fun _ => abs_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal (Lp.memLp (J u)).integrable_sq (ae_of_all _ fun _ => sq_nonneg _),
    norm,ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
    ← Real.sqrt_eq_rpow,Real.sqrt_sq (norm_nonneg _)] at H
  have fin := ENNReal.mul_ne_top (ENNReal.mul_ne_top (measure_ne_top P A) kf)
    (ENNReal.ofReal_ne_top (r := ‖u‖))
  have nonneg : 0 ≤ ∫ z, |J u z| ∂P.restrict A := integral_nonneg fun _ => abs_nonneg _
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal nonneg,
    ENNReal.toReal_ofReal (norm_nonneg _),Measure.real] using ENNReal.toReal_mono fin H

#print axioms retained_local_white_moment
end KiwiLean.R007.Gaussian
