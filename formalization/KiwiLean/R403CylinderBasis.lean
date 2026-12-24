import KiwiLean.R403ProductBasis
import KiwiLean.R403CylinderChart

/-! # Resonant exponential synthesis on a transverse cylinder

Starting with a real-frequency Riesz basis on the projection, tensor
it with the ordinary vertical Fourier series and transfer the result
through the generator-adapted chart. Every resulting character is
periodic in the generator v.
-/

set_option autoImplicit false

open Set Filter MeasureTheory Module
open scoped ENNReal lp Classical Topology Pointwise Real

noncomputable section
namespace KiwiLean.R403.Riesz

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ D]
    (e : E ≃L[ℝ] (D × ℝ)) {v : E} {A : Set E}


private theorem cylinder_dual (t : D) (n : ℤ) :
    ∃ r : E, ∀ x, rieszWave r x = rieszWave t (e x).1 * mode n (e x).2 := by
  let l := (InnerProductSpace.toDual ℝ D t).comp (baseProjection e) +
    ((2 * π * n : ℝ)) • ((ContinuousLinearMap.snd ℝ D ℝ).comp e.toContinuousLinearMap)
  refine ⟨(InnerProductSpace.toDual ℝ E).symm l, fun x => ?_⟩
  rw [rieszWave, InnerProductSpace.toDual_symm_apply, rieszWave, mode, ← Complex.exp_add]
  congr 1
  change ↑(inner ℝ t (e x).1 + (2 * π * n) * (e x).2) * Complex.I = _
  push_cast
  ring

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace D] [BorelSpace D]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] in
theorem cylinder_measurable (ha : IsCompact A) : MeasurableSet (cylinder e A) :=
  ((base_compact e ha).measurableSet.prod measurableSet_Ioc).preimage e.continuous.measurable

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem actual_product {Λ : Set D} (ha : IsCompact A)
    {S : ℓ²(Λ, ℂ) ≃L[ℂ] Lp ℂ 2 (volume.restrict (baseSet e A))}
    (hs : Synthesizes S.toContinuousLinearMap Subtype.val) :
    let ρ := ((volume : Measure D).prod (volume : Measure ℝ)).restrict
      (baseSet e A ×ˢ Ioc (0:ℝ) 1)
    ∃ W : ℓ²(Λ × ℤ, ℂ) ≃L[ℂ] Lp ℂ 2 ρ,
      ∀ p : Λ × ℤ, ∀ᵐ z ∂ρ,
        W (impulse p) z = rieszWave (p.1 : D) z.1 * mode p.2 z.2 := by
  dsimp only
  rw [← Measure.prod_restrict]
  have : IsFiniteMeasure (volume.restrict (baseSet e A)) :=
    isFiniteMeasure_restrict.mpr (base_compact e ha).measure_lt_top.ne
  obtain ⟨W,hw⟩ := cylinder_synthesis S
  refine ⟨W, ?_⟩
  rintro ⟨i,j⟩
  filter_upwards [hw i j, (Measure.quasiMeasurePreserving_fst
    (ν := volume.restrict (Ioc (0:ℝ) 1))).ae (hs i)] with z h₁ h₂
  change S (impulse i) z.1 = rieszWave (i : D) z.1 at h₂
  exact h₁.trans (congrArg (fun c => c * mode j z.2) h₂)

set_option maxHeartbeats 650000 in
theorem cylinder_basis (μ : Measure E) [μ.IsAddHaarMeasure] (hv : e v = (0,1))
    (ha : IsCompact A) (h : HasExponentialBasis (volume.restrict (baseSet e A))) :
    ∃ (Λ : Set D) (t : Λ × ℤ → E)
      (S : ℓ²(Λ × ℤ, ℂ) ≃L[ℂ] Lp ℂ 2 (μ.restrict (cylinder e A))),
      Λ.Countable ∧ Synthesizes S.toContinuousLinearMap t ∧ ∀ i, rieszWave (t i) v = 1 := by
  obtain ⟨Λ,hΛ,S,hs⟩ := h
  have hs' : Synthesizes S.toContinuousLinearMap Subtype.val := hs
  obtain ⟨W,hw⟩ := actual_product e ha hs'
  let ν := μ.map e
  let ρ := (volume : Measure D).prod (volume : Measure ℝ)
  let C := baseSet e A ×ˢ Ioc (0:ℝ) 1
  let : ν.IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  have hp : MeasurePreserving e μ ν := ⟨e.continuous.measurable, rfl⟩
  have hq : MeasurePreserving e (μ.restrict (cylinder e A)) (ν.restrict C) :=
    hp.restrict_preimage ((base_compact e ha).measurableSet.prod measurableSet_Ioc)
  obtain ⟨R,hr⟩ := transport hq e.symm.continuous.measurable
    (Eventually.of_forall fun x => e.symm_apply_apply x)
  obtain ⟨P,hp'⟩ := haar_transport ρ ν C
  choose t ht using fun p : Λ × ℤ => cylinder_dual e (p.1 : D) p.2
  refine ⟨Λ, t, (W.trans P).trans R, hΛ, fun p => ?_, fun p => ?_⟩
  · have hh := (hp' (W (impulse p))).trans (haar_ae ρ ν C (hw p))
    have h' := (hr (P (W (impulse p)))).trans (hq.quasiMeasurePreserving.ae hh)
    exact h'.mono fun x hx => hx.trans (ht p x).symm
  · rw [ht, hv]
    simp [rieszWave, mode_one]

end KiwiLean.R403.Riesz
