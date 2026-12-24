import KiwiLean.R403Multiplier

/-!
# R403: projection identities for the stationary Fourier multiplier

The symmetry and convolution laws for the unmodulated physical kernel give
self-adjointness and idempotence for every stationary frequency. All
integrals are strong integrals on vectors; no operator-norm continuity of
the translations is needed.
-/

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal ComplexInnerProductSpace ComplexConjugate
noncomputable section
namespace KiwiLean.R403.StationaryFormula

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ : Measure E} [ρ.IsAddHaarMeasure] {M B T : E → H →L[ℂ] H}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma wave_neg (t y : E) : wave t (-y) = conj (wave t y) := by
  simp [wave, inner_neg_right, ← Complex.exp_conj]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma wave_add_right (t y z : E) : wave t (y + z) = wave t y * wave t z := by
  simp [wave, inner_add_right, add_mul, Complex.exp_add]

/-- The two identities for the translated physical kernel,
before modulation by the frequency parameter. -/
structure KernelLaws (ρ : Measure E) (B T : E → H →L[ℂ] H) : Prop where
  symmetry : ∀ y x z, ⟪x, B (-y) (T (-y) z)⟫ = ⟪B y (T y x), z⟫
  convolution : ∀ z x, (∫ y, B y (T y (B (z - y) (T (z - y) x))) ∂ρ) = B z (T z x)

variable (h : StationaryFormula ρ M B T)

include h in
lemma selfAdjoint (hk : KernelLaws ρ B T) (t : E) : IsSelfAdjoint (M t) := by
  change star (M t) = M t
  rw [ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_left, ← inner_conj_symm (M t x) z, h.formula, h.formula,
    ← integral_inner (h.integrable_action t z), ← integral_inner (h.integrable_action t x),
    ← integral_conj, ← integral_neg_eq_self (fun y ↦ ⟪x, wave t y • B y (T y z)⟫) ρ]
  apply integral_congr_ae
  refine Eventually.of_forall fun y ↦ ?_
  simp only [wave_neg, inner_smul_right, hk.symmetry, map_mul, inner_conj_symm]

variable [SeparableSpace H]

include h in
omit [CompleteSpace H] in
lemma iterated_integrable (t : E) (x : H) :
    Integrable (Function.uncurry (fun y z ↦
      wave t z • B y (T y (B (z - y) (T (z - y) x))))) (ρ.prod ρ) := by
  let k := fun (y z : E) ↦ wave t (y + z) • B y (T y (B z (T z x)))
  have hi : Integrable (Function.uncurry k) (ρ.prod ρ) := by
    let : MeasurableSpace H := borel H
    let : BorelSpace H := ⟨rfl⟩
    have hc (z : E) : Continuous (fun y ↦ k y z) :=
      (show Continuous (fun y ↦ wave t (y + z)) by unfold wave; fun_prop).smul
        (h.multiplier.clm_apply (h.action _))
    have hm (y : E) : Measurable (k y) :=
      ((show Continuous (fun z ↦ wave t (y + z)) by unfold wave; fun_prop).smul
        ((B y).continuous.comp ((T y).continuous.comp
          (h.multiplier.clm_apply (h.action x))))).measurable
    have hb : Integrable (fun y ↦ ‖B y‖) ρ :=
      (h.multiplier.integrable_of_hasCompactSupport h.compact).norm
    refine (hb.mul_prod (hb.mul_const ‖x‖)).mono'
      (measurable_uncurry_of_continuous_of_measurable hc hm).aestronglyMeasurable ?_
    refine Eventually.of_forall fun ⟨y,z⟩ ↦ ?_
    change ‖wave t (y + z) • B y (T y (B z (T z x)))‖ ≤ ‖B y‖ * (‖B z‖ * ‖x‖)
    rw [norm_smul, norm_wave, one_mul]
    apply ((B y).le_opNorm _).trans
    rw [h.isometry]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [h.isometry] using (B z).le_opNorm (T z x)
  have he := (measurePreserving_prod_sub ρ ρ).integrable_comp_of_integrable hi
  apply he.congr
  refine Eventually.of_forall fun ⟨y,z⟩ ↦ ?_
  simp only [Function.comp_apply, Function.uncurry_apply_pair, k, add_sub_cancel]

include h in
omit [SeparableSpace H] [FiniteDimensional ℝ E] in
lemma twice (t : E) (x : H) :
    M t (M t x) = ∫ y, ∫ z,
      wave t z • B y (T y (B (z - y) (T (z - y) x))) ∂ρ ∂ρ := by
  rw [h.formula]
  apply integral_congr_ae
  refine Eventually.of_forall fun y ↦ ?_
  rw [h.formula]
  let L : H →L[ℂ] H := wave t y • (B y ∘L T y)
  change L (∫ z, wave t z • B z (T z x) ∂ρ) = _
  rw [← L.integral_comp_comm (h.integrable_action _ _),
    ← integral_sub_right_eq_self (fun z ↦ L (wave t z • B z (T z x))) y]
  apply integral_congr_ae
  refine Eventually.of_forall fun z ↦ ?_
  have hw : wave t (z - y) * wave t y = wave t z := by rw [← wave_add_right, sub_add_cancel]
  simp only [L, smul_apply, ContinuousLinearMap.comp_apply, map_smul, smul_smul, hw]

include h in
theorem projection (hk : KernelLaws ρ B T) (t : E) : IsStarProjection (M t) := by
  refine ⟨?_, h.selfAdjoint hk t⟩
  apply ContinuousLinearMap.ext
  intro x
  rw [mul_apply_eq_comp, h.twice, integral_integral_swap (h.iterated_integrable t x), h.formula]
  apply integral_congr_ae
  refine Eventually.of_forall fun z ↦ ?_
  dsimp only
  rw [integral_smul, hk.convolution]

#print axioms selfAdjoint
#print axioms projection

end KiwiLean.R403.StationaryFormula
