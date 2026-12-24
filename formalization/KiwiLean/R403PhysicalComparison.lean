import KiwiLean.R403StationaryTransference
import KiwiLean.R403StationaryKernel
import KiwiLean.R403KernelProjection
import KiwiLean.R403SpectralRules

/-!
# R403: from physical angle and finite-window formulas to polytopality

This is **conditional on the physical and spectral data**, not a theorem
from a Riesz basis. In particular it does not yet construct the hull,
projectors, or modulated restrictions. The stationary comparison M, the
comparison inequality, spectral calculus and zero atom are all derived.
-/

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403

universe w

variable {E : Type w} {H D X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ : Measure E} [ρ.IsAddHaarMeasure] {B T : E → H →L[ℂ] H}

/-- Constructing the strong multiplier (1) without assuming an
operator-valued Bochner integral exists. -/
theorem exists_stationary_formula (ρ : Measure E) [ρ.IsAddHaarMeasure]
    (hi : ∀ y x, ‖T y x‖ = ‖x‖) (ht : ∀ x, Continuous (fun y ↦ T y x))
    (hb : Continuous B) (hc : HasCompactSupport B) :
    ∃ M, StationaryFormula ρ M B T := by
  have ha (t : E) (x : H) : Integrable (fun y ↦ wave t y • B y (T y x)) ρ := by
    have hu : Continuous (fun y ↦ wave t y • B y (T y x)) :=
      (show Continuous (wave t) by unfold wave; fun_prop).smul (hb.clm_apply (ht x))
    refine hu.integrable_of_hasCompactSupport (hc.mono ?_)
    intro y hy he
    exact hy (by simp [he])
  let L (t : E) : H →ₗ[ℂ] H := {
    toFun := fun x ↦ ∫ y, wave t y • B y (T y x) ∂ρ
    map_add' := by
      intro x z
      simp only [map_add, smul_add, integral_add (ha t x) (ha t z)]
    map_smul' := by
      intro c x
      simp only [RingHom.id_apply, map_smul, smul_comm (wave _ _) c, integral_smul] }
  have hn (t : E) (x : H) : ‖L t x‖ ≤ (∫ y, ‖B y‖ ∂ρ) * ‖x‖ := by
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← integral_mul_const]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono (ha t x).norm ((hb.integrable_of_hasCompactSupport hc).norm.mul_const _)
    intro y
    dsimp only
    rw [norm_smul, StationaryFormula.norm_wave, one_mul]
    simpa only [hi] using (B y).le_opNorm (T y x)
  exact ⟨fun t ↦ (L t).mkContinuous _ (hn t), hi, ht, hb, hc, fun _ _ ↦ rfl⟩

open Transfer

variable [FiniteDimensional ℝ E] [CompleteSpace H] [SeparableSpace H]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    [MeasurableSpace X] {K : Set E} {W : Window K}
    {A : D →L[ℂ] D} {Q : X → D →L[ℂ] D} {μ : Measure X}
    {P : Set E → H →L[ℂ] H} {γ : ℝ}

/-- The stationary data needed in §2 from the **physical** projection gap,
scalar spectral information, kernel laws and normalized finite compressions. -/
theorem stationary_of_compressions
    (ν : Measure E) [ν.IsAddHaarMeasure] (hK : Convex ℝ K)
    (ha : IsStarProjection A) (hq : ∀ᵐ ω ∂μ, IsStarProjection (Q ω))
    (hγ : 0 ≤ γ) (hgap : ∀ᵐ ω ∂μ, ‖A - Q ω‖ ≤ γ)
    (hp : ∀ U, MeasurableSet U → IsStarProjection (P U)) (hm : HasMoments P T)
    (hi : ∀ y x, ‖T y x‖ = ‖x‖) (ht : ∀ x, Continuous (fun y ↦ T y x))
    (hv : ∃ v, ‖v‖ = 1 ∧ ∀ y, T y v = v)
    (hb : Continuous B) (hs : HasCompactSupport B)
    (hk : StationaryFormula.KernelLaws ρ B T) (C : Compression ρ μ W A Q B T) :
    Spectral P ∧ (∃ v, v ≠ 0 ∧ P {0} v = v) ∧
    ∃ M, StationaryFormula ρ M B T ∧ Continuous M ∧ (∀ t, IsStarProjection (M t)) ∧
      ∀ᵐ t ∂ν, ‖P (cutoff K t) - M t‖ ≤ γ := by
  obtain ⟨v, h₁, h₂⟩ := hv
  obtain ⟨M, h⟩ := exists_stationary_formula ρ hi ht hb hs
  have hP := hm.spectral hp
  refine ⟨hP, ⟨v, norm_ne_zero_iff.mp (by rw [h₁]; exact one_ne_zero),
    atom_of_invariant hm (hp _ (measurableSet_singleton _)) v h₁ h₂⟩,
    M, h, h.continuous, h.projection hk, ?_⟩
  exact C.comparison ν hK ha hq hγ hgap hP (fun U hU ↦ (hp U hU).isSelfAdjoint)
    hm h (h.projection hk)

/-- No phase or twisted packet data are required for polytopality. -/
theorem polytope_of_compressions
    (ν : Measure E) [ν.IsAddHaarMeasure]
    (hK : Convex ℝ K) (hc : IsCompact K) (ho : (interior K).Nonempty)
    (ha : IsStarProjection A) (hq : ∀ᵐ ω ∂μ, IsStarProjection (Q ω))
    (hγ : 0 ≤ γ) (hlt : γ < 1) (hgap : ∀ᵐ ω ∂μ, ‖A - Q ω‖ ≤ γ)
    (hp : ∀ U, MeasurableSet U → IsStarProjection (P U)) (hm : HasMoments P T)
    (hi : ∀ y x, ‖T y x‖ = ‖x‖) (ht : ∀ x, Continuous (fun y ↦ T y x))
    (hv : ∃ v, ‖v‖ = 1 ∧ ∀ y, T y v = v)
    (hb : Continuous B) (hs : HasCompactSupport B)
    (hk : StationaryFormula.KernelLaws ρ B T) (C : Compression ρ μ W A Q B T) :
    ∃ V : Set E, V.Finite ∧ convexHull ℝ V = K := by
  obtain ⟨hP, hatom, M, _, hM, hproj, hcmp⟩ :=
    stationary_of_compressions ν hK ha hq hγ hgap hp hm hi ht hv hb hs hk C
  exact polytope_of_stationary ν hK hc ho hP hatom hM
    (fun z x ↦ by rw [← mul_apply_eq_comp, (hproj z).isIdempotentElem.eq]) hγ hlt hcmp

variable {F : (E →L[ℝ] ℝ) → Type*} [∀ f, NormedAddCommGroup (F f)]
    [∀ f, InnerProductSpace ℂ (F f)] [∀ f, CompleteSpace (F f)]

/-- With the extra phase and twisted translation data, the two closed
supporting sections have equal area for every direction. -/
theorem balanced_sections_of_compressions
    (ν : Measure E) [ν.IsAddHaarMeasure]
    (hK : Convex ℝ K) (hc : IsCompact K) (ho : (interior K).Nonempty)
    (ha : IsStarProjection A) (hq : ∀ᵐ ω ∂μ, IsStarProjection (Q ω))
    (hγ : 0 ≤ γ) (hlt : γ < 1) (hgap : ∀ᵐ ω ∂μ, ‖A - Q ω‖ ≤ γ)
    (hp : ∀ U, MeasurableSet U → IsStarProjection (P U)) (hm : HasMoments P T)
    (hi : ∀ y x, ‖T y x‖ = ‖x‖) (ht : ∀ x, Continuous (fun y ↦ T y x))
    (hv : ∃ v, ‖v‖ = 1 ∧ ∀ y, T y v = v)
    (hb : Continuous B) (hs : HasCompactSupport B)
    (hk : StationaryFormula.KernelLaws ρ B T) (C : Compression ρ μ W A Q B T)
    (hsys : ∀ (f : E →L[ℝ] ℝ), f ≠ 0 → ∀ {ι : Type w} [Finite ι] (S : Slab E f.ker ι),
      S.ClosedDescription K → S.tangent = f.ker.subtypeL → (S.height = f ∨ S.height = -f) →
      Nonempty (S.TranslationPlane P B T (F f))) :
    ∀ (f : E →L[ℝ] ℝ), f ≠ 0 → ∀ p ∈ K, ∀ q ∈ K, (∀ x ∈ K, f p ≤ f x) →
      (∀ x ∈ K, f x ≤ f q) → ∀ (η : Measure f.ker), ∀ [η.IsAddHaarMeasure],
      η {v : f.ker | p + v ∈ K} = η {v : f.ker | q + v ∈ K} := by
  obtain ⟨hP, hatom, M, h, hM, hproj, hcmp⟩ :=
    stationary_of_compressions ν hK ha hq hγ hgap hp hm hi ht hv hb hs hk C
  exact balanced_sections_of_translations ν hK hc ho hP
    (fun U hU ↦ (hp U hU).isSelfAdjoint) hatom hM hproj hγ hlt hcmp hm h hsys

#print axioms exists_stationary_formula
#print axioms stationary_of_compressions
#print axioms polytope_of_compressions
#print axioms balanced_sections_of_compressions

end KiwiLean.R403
