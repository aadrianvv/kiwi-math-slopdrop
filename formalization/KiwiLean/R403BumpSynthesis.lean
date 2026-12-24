import KiwiLean.R403BandSpace

/-!
# R403: synthesis by disjoint translates of one physical bump

For the angular frequencies λ in the Riesz hypothesis, the translated
physical function v ↦ b(v + λ/(2π)) has classical transform equal to
the character at λ times the original transform. Disjoint supports make
the resulting synthesis an isometric embedding of the entire ℓ² space.
-/

open Filter MeasureTheory Set TopologicalSpace Topology FourierTransform
open scoped ENNReal lp ComplexInnerProductSpace Classical Real
noncomputable section
namespace KiwiLean.R403.Band

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {t : ι → E} {r : ℝ} {b : E → ℂ}

/-- Right translation by the angular frequency divided by 2π. -/
def moved (b : E → ℂ) (z : E) (v : E) : ℂ := b (v + (2 * π)⁻¹ • z)

lemma fourier_moved (z x : E) :
    𝓕 (moved b z) x = 𝓕 b x * rieszWave z x := by
  have he := congrFun (VectorFourier.fourierIntegral_comp_add_right
    Real.fourierChar volume (innerₗ E) b ((2 * π)⁻¹ • z)) x
  change 𝓕 (moved b z) x = 𝐞 (inner ℝ ((2 * π)⁻¹ • z) x) • 𝓕 b x at he
  rw [he, real_inner_smul_left, Circle.smul_def, Real.fourierChar_apply,
    mul_inv_cancel_left₀ (by positivity : 2 * π ≠ 0), smul_eq_mul, mul_comm]
  rfl

lemma moved_integrable (hb : Integrable b) (z : E) : Integrable (moved b z) :=
  (measurePreserving_add_right volume _).integrable_comp_of_integrable hb

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma moved_disjoint
    (ht : ∀ i j, i ≠ j → r ≤ dist (t i) (t j))
    (hz : ∀ v, (2 * π)⁻¹ * r / 2 ≤ ‖v‖ → b v = 0)
    {i j : ι} (hij : i ≠ j) (v : E) :
    moved b (t i) v = 0 ∨ moved b (t j) v = 0 := by
  have he := mul_le_mul_of_nonneg_left (ht i j hij) (by positivity : 0 ≤ (2 * π)⁻¹)
  have he' : (2 * π)⁻¹ * r ≤ dist (v + (2 * π)⁻¹ • t i) (v + (2 * π)⁻¹ • t j) := by
    rw [dist_add_left, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
    rwa [dist_eq_norm] at he
  rw [dist_eq_norm] at he'
  have hu := he'.trans (norm_sub_le _ _)
  by_cases h : (2 * π)⁻¹ * r / 2 ≤ ‖v + (2 * π)⁻¹ • t i‖
  · exact Or.inl (hz _ h)
  · exact Or.inr (hz _ (by linarith))

/-- The isometric bump synthesis maps each standard basis vector to the
corresponding translate. -/
theorem bump_synthesis
    (ht : ∀ i j, i ≠ j → r ≤ dist (t i) (t j))
    (hb : MemLp b 2 volume) (hu : (eLpNorm b 2 volume).toReal = 1)
    (hz : ∀ v, (2 * π)⁻¹ * r / 2 ≤ ‖v‖ → b v = 0) :
    ∃ J : ℓ²(ι, ℂ) →ₗᵢ[ℂ] Lp (α := E) ℂ 2,
      ∀ i, ⇑(J (impulse i)) =ᵐ[volume] moved b (t i) := by
  have hm (i : ι) : MemLp (moved b (t i)) 2 volume :=
    hb.comp_measurePreserving (measurePreserving_add_right volume _)
  let a i := (hm i).toLp _
  have he (i) : ⇑(a i) =ᵐ[volume] moved b (t i) := (hm i).coeFn_toLp
  have ho : Orthonormal ℂ a := by
    constructor
    · intro i
      unfold a
      rw [Lp.norm_toLp]
      exact (congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hb.aestronglyMeasurable
        (measurePreserving_add_right volume ((2 * π)⁻¹ • t i)))).trans hu
    · intro i j hij
      rw [L2.inner_def]
      apply integral_eq_zero_of_ae
      filter_upwards [he i, he j] with v h₁ h₂
      rw [h₁, h₂]
      rcases moved_disjoint ht hz hij v with h | h <;> simp [h]
  refine ⟨ho.orthogonalFamily.linearIsometry, fun i ↦ ?_⟩
  rw [impulse, OrthogonalFamily.linearIsometry_apply_single,
    LinearIsometry.toSpanSingleton_apply, one_smul]
  exact he i

end KiwiLean.R403.Band

namespace KiwiLean.R403.Band

variable {ι H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Equality of bounded maps on all impulses implies equality everywhere. -/
lemma impulse_ext {U V : ℓ²(ι, ℂ) →L[ℂ] H} (h : ∀ i, U (impulse i) = V (impulse i)) : U = V := by
  apply ContinuousLinearMap.ext
  intro f
  have hs : HasSum (fun i ↦ f i • impulse i) f := by
    simpa only [impulse, ← lp.single_smul, smul_eq_mul, mul_one] using
      (lp.hasSum_single ENNReal.ofNat_ne_top f)
  have hu := U.hasSum hs
  have hv := V.hasSum hs
  simp only [map_smul, h] at hu
  simp only [map_smul] at hv
  exact hu.unique hv

#print axioms fourier_moved
#print axioms bump_synthesis
#print axioms impulse_ext

end KiwiLean.R403.Band
