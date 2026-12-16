import KiwiLean.R403RieszPolytopality

/-!
# R403: using different invariant spaces at the two supporting planes

The normal eigenspace can be constructed separately on each oriented
slab. In particular no transport between the types of the invariant
spaces of the two opposite orientations is needed.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal
noncomputable section
namespace KiwiLean.R403.Transfer.Action.Realization

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {K : Set E}
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
    [SeparableSpace (Lp ℂ 2 μ)]
    {ρ : Measure E} [ρ.IsAddHaarMeasure] {γ : ℝ} {a : Action E μ} {k : Kernel E X}
    {P : Set E → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {M B : E → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}

local notation "H" => Lp ℂ 2 μ

theorem balanced_sections (d : a.Realization k K ρ B M P γ)
    (hc : IsCompact K) (hK : Convex ℝ K) (ho : (interior K).Nonempty)
    (hsys : ∀ (f : E →L[ℝ] ℝ), f ≠ 0 → ∀ {ι : Type u} [Finite ι] (S : Slab E f.ker ι),
      S.ClosedDescription K → S.tangent = f.ker.subtypeL → (S.height = f ∨ S.height = -f) →
      ∃ (F : Submodule ℂ H) (_ : CompleteSpace F), Nonempty (S.TranslationPlane P B a.koopman F)) :
    ∀ (f : E →L[ℝ] ℝ), f ≠ 0 → ∀ p ∈ K, ∀ q ∈ K, (∀ x ∈ K, f p ≤ f x) →
      (∀ x ∈ K, f x ≤ f q) → ∀ (η : Measure f.ker), ∀ [η.IsAddHaarMeasure],
      η {v : f.ker | p + v ∈ K} = η {v : f.ker | q + v ∈ K} := by
  obtain ⟨V, hV, hull⟩ := polytope_of_stationary volume hK hc ho d.spectral d.atom d.continuous
    (fun z x ↦ by rw [← mul_apply_eq_comp, (d.projection z).isIdempotentElem.eq])
    d.nonneg d.strict d.comparison
  refine balanced_sections_of_patches hV hull hK ho ?_
  intro f hf ι hi S hs ht hh δ hδ
  obtain ⟨F, hF, ⟨R⟩⟩ := hsys f hf S hs ht (Or.inl hh)
  obtain ⟨F', hF', ⟨R'⟩⟩ := hsys f hf (S.opposite δ) (S.opposite_description hδ hs) ht
    (Or.inr (congrArg Neg.neg hh))
  have hinj : Function.Injective S.tangent := by rw [ht]; exact Subtype.val_injective
  have hT : S.FullTangent := by
    intro w hw
    rw [hh] at hw
    exact ⟨⟨w, hw⟩, by rw [ht]; rfl⟩
  have hT' : (S.opposite δ).FullTangent := by
    intro x hx
    exact hT x (by simpa [Slab.opposite] using hx)
  have he : (S.opposite δ).height (-δ) = (S.opposite δ).width := by
    simp [Slab.opposite, hδ]
  have hself := fun U hU ↦ (d.projections U hU).isSelfAdjoint
  let L := R.toCovariant d.spectral hself d.moments d.formula K
  let L' := R'.toCovariant d.spectral hself d.moments d.formula K
  apply le_antisymm (L.area_le volume hT hinj hc hs d.spectral hself d.continuous d.projection
    d.nonneg d.strict d.comparison hδ)
  have h := L'.area_le volume hT' hinj hc (S.opposite_description hδ hs)
    d.spectral hself d.continuous d.projection d.nonneg d.strict d.comparison he
  simpa only [Slab.opposite_patch, zero_add, neg_add_cancel] using h

#print axioms balanced_sections

end KiwiLean.R403.Transfer.Action.Realization
