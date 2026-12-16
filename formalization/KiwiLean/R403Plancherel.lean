import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# R403 §5: Fourier testing on a tangent plane

We use vector-valued Plancherel, with the classical integral as a continuous
representative for functions in both L¹ and L². No finite-dimensionality
assumption is made on the Hilbert space of normal-invariant sections.
-/

open Filter MeasureTheory SchwartzMap FourierTransform
open scoped ENNReal ComplexInnerProductSpace ComplexConjugate
noncomputable section
namespace KiwiLean.R403.Trace

variable {L H : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Only the real-valued Schwartz tests are needed for distributional uniqueness. -/
theorem schwartz_ext {f g : L → H} (hf : LocallyIntegrable f) (hg : LocallyIntegrable g)
    (ht : ∀ φ : 𝓢(L, ℂ), (∀ x, conj (φ x) = φ x) →
      ∫ x, φ x • f x = ∫ x, φ x • g x) :
    f =ᵐ[volume] g := by
  apply ae_eq_of_integral_contDiff_smul_eq hf hg
  intro u hu hc
  have hc' : HasCompactSupport (Complex.ofRealCLM ∘ u) := hc.comp_left rfl
  have hu' := Complex.ofRealCLM.contDiff.comp hu
  simpa using ht (hc'.toSchwartzMap hu') (by simp)

omit [CompleteSpace H] in
theorem classical_continuous {f : L → H} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

omit [CompleteSpace H] in
theorem classical_zero (f : L → H) : 𝓕 f 0 = ∫ x, f x := by
  simp [Real.fourier_eq]

theorem classical_pair {f : L → H} (hf : Integrable f) (φ : 𝓢(L, ℂ)) :
    ∫ x, 𝓕 φ x • f x = ∫ x, φ x • 𝓕 f x := by
  simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ L) Real.continuous_fourierChar continuous_inner φ.integrable hf

theorem plancherel_pair (f : Lp (α := L) H 2) (φ : 𝓢(L, ℂ)) :
    ∫ x, 𝓕 φ x • f x = ∫ x, φ x • (𝓕 f : Lp (α := L) H 2) x := by
  rw [← Lp.toTemperedDistribution_apply, ← Lp.toTemperedDistribution_apply,
    ← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply]

theorem plancherel_inv_pair (f : Lp (α := L) H 2) (φ : 𝓢(L, ℂ)) :
    ∫ x, 𝓕⁻ φ x • f x = ∫ x, φ x • (𝓕⁻ f : Lp (α := L) H 2) x := by
  rw [← Lp.toTemperedDistribution_apply, ← Lp.toTemperedDistribution_apply,
    ← Lp.fourierInv_toTemperedDistribution_eq, TemperedDistribution.fourierInv_apply]

/-- A continuous representative for a Plancherel transform. -/
theorem plancherel_repr (f : Lp (α := L) H 2) {a : L → H}
    (ha : Integrable a) (h : (⇑f) =ᵐ[volume] a) :
    (⇑(𝓕 f : Lp (α := L) H 2)) =ᵐ[volume] 𝓕 a := by
  apply schwartz_ext ((Lp.memLp (𝓕 f)).locallyIntegrable (by norm_num))
      (classical_continuous ha).locallyIntegrable
  intro φ _
  rw [← plancherel_pair f, ← classical_pair ha]
  exact integral_congr_ae (h.mono fun _ he ↦ by simp only [he])

/-- An elementary tensor in the Hilbert space of sections. -/
def packet (φ : 𝓢(L, ℂ)) (v : H) : Lp (α := L) H 2 :=
  (φ.postcompCLM ((1 : ℂ →L[ℂ] ℂ).smulRight v)).toLp 2

omit [CompleteSpace H] in
lemma packet_ae (φ : 𝓢(L, ℂ)) (v : H) :
    ∀ᵐ x, packet φ v x = φ x • v := by
  exact SchwartzMap.coeFn_toLp _ _ _

lemma packet_inv_ae (φ : 𝓢(L, ℂ)) (v : H) :
    ∀ᵐ x, 𝓕⁻ (packet φ v) x = 𝓕⁻ φ x • v := by
  unfold packet
  rw [SchwartzMap.toLp_fourierInv_eq]
  filter_upwards [SchwartzMap.coeFn_toLp (𝓕⁻ (φ.postcompCLM ((1 : ℂ →L[ℂ] ℂ).smulRight v))) 2 volume] with x hx
  rw [hx, SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe,
    Real.fourierInv_eq, Real.fourierInv_eq]
  simp [Circle.smul_def, smul_smul, integral_smul_const]

theorem conj_inv {φ : 𝓢(L, ℂ)} (h : ∀ x, conj (φ x) = φ x) (s : L) :
    conj (𝓕⁻ φ s) = 𝓕 φ s := by
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe,
    Real.fourierInv_eq, Real.fourier_eq, ← integral_conj]
  simp [Circle.smul_def, h]

omit [CompleteSpace H] in
lemma integrable_twist (φ : 𝓢(L, ℂ)) (f : Lp (α := L) H 2) :
    Integrable (fun x ↦ φ x • f x) :=
  memLp_one_iff_integrable.mp ((φ.memLp 2).smul (Lp.memLp f))

/-- Moving a Fourier transform to the other side of a Hilbert pairing. -/
lemma move_fourier (f g : Lp (α := L) H 2) :
    ⟪𝓕 f, g⟫ = ⟪f, 𝓕⁻ g⟫ := by
  rw [← Lp.inner_fourier_eq f (𝓕⁻ g), fourier_fourierInv_eq]

#print axioms plancherel_repr
#print axioms packet_inv_ae

end KiwiLean.R403.Trace
