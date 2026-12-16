import KiwiLean.R403OffLattice
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Transporting bounded synthesis by a finite translate-cover

Restricting to a measurable window, translating, and extending by zero
are contractions. A finite cover therefore supplies a bounded synthesis
operator on a larger compact set. The same copying operation also
identifies the periodic part of L² on two different fundamental strips.
-/

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ENNReal lp Classical Topology Pointwise

noncomputable section
namespace KiwiLean.R403.Riesz

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {A B Ω : Set E}

private theorem window_le (μ : Measure E) (Ω : Set E) (hb : MeasurableSet B) (hba : B ⊆ A) :
    (μ.restrict Ω).restrict B ≤ μ.restrict A := by
  rw [Measure.restrict_restrict hb]
  exact Measure.restrict_mono_set μ (inter_subset_left.trans hba)

private def windowValue (Ω : Set E) (hb : MeasurableSet B) (hba : B ⊆ A)
    (f : Lp ℂ 2 (μ.restrict A)) : Lp ℂ 2 (μ.restrict Ω) :=
  MemLp.toLp (B.indicator f) ((memLp_indicator_iff_restrict hb.nullMeasurableSet).mpr
    ((Lp.memLp f).mono_measure (window_le μ Ω hb hba)))

private theorem windowValue_coe (Ω : Set E) (hb : MeasurableSet B) (hba : B ⊆ A)
    (f : Lp ℂ 2 (μ.restrict A)) :
    ⇑(windowValue Ω hb hba f) =ᵐ[μ.restrict Ω] B.indicator f := MemLp.coeFn_toLp _

private theorem windowValue_bound (Ω : Set E) (hb : MeasurableSet B) (hba : B ⊆ A)
    (f : Lp ℂ 2 (μ.restrict A)) : ‖windowValue Ω hb hba f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul, windowValue, Lp.norm_toLp, Lp.norm_def,
    eLpNorm_indicator_eq_eLpNorm_restrict hb.nullMeasurableSet]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure _ (window_le μ Ω hb hba))

private def window (μ : Measure E) (Ω : Set E) (hb : MeasurableSet B) (hba : B ⊆ A) :
    Lp ℂ 2 (μ.restrict A) →L[ℂ] Lp ℂ 2 (μ.restrict Ω) :=
  let T : Lp ℂ 2 (μ.restrict A) →ₗ[ℂ] Lp ℂ 2 (μ.restrict Ω) := {
    toFun := windowValue Ω hb hba
    map_add' := by
      intro f g
      apply Lp.ext
      have ha := ae_mono (window_le μ Ω hb hba) (Lp.coeFn_add f g)
      filter_upwards [windowValue_coe Ω hb hba (f+g), (ae_restrict_iff' hb).mp ha,
        windowValue_coe Ω hb hba f, windowValue_coe Ω hb hba g,
        Lp.coeFn_add (windowValue Ω hb hba f) (windowValue Ω hb hba g)] with x h₁ h₂ h₃ h₄ h₅
      rw [h₁, h₅, Pi.add_apply, h₃, h₄]
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx, h₂ hx, Pi.add_apply]
      · simp [hx]
    map_smul' := by
      intro r f
      apply Lp.ext
      have ha := ae_mono (window_le μ Ω hb hba) (Lp.coeFn_smul r f)
      filter_upwards [windowValue_coe Ω hb hba (r • f), (ae_restrict_iff' hb).mp ha,
        windowValue_coe Ω hb hba f, Lp.coeFn_smul r (windowValue Ω hb hba f)] with x h₁ h₂ h₃ h₄
      rw [RingHom.id_apply, h₁, h₄, Pi.smul_apply, h₃]
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx, indicator_of_mem hx, h₂ hx, Pi.smul_apply]
      · simp [hx] }
  T.mkContinuous 1 (windowValue_bound Ω hb hba)

variable [NormedAddCommGroup E] [BorelSpace E]

/-- Pull back on the part of the target inside the translated source. -/
theorem copy_piece (μ : Measure E) [μ.IsAddRightInvariant] (Ω : Set E) (u : E)
    (hA : MeasurableSet A) (hb : MeasurableSet B) (hba : ∀ x ∈ B, x + u ∈ A) :
    ∃ T : Lp ℂ 2 (μ.restrict A) →L[ℂ] Lp ℂ 2 (μ.restrict Ω),
      ∀ f, ⇑(T f) =ᵐ[μ.restrict Ω] B.indicator (fun x => f (x+u)) := by
  have hm := (measurePreserving_add_right μ u).restrict_preimage hA
  have hh : B ⊆ (fun x => x+u) ⁻¹' A := fun x hx => hba x hx
  let R : Lp ℂ 2 (μ.restrict A) →ₗᵢ[ℂ] Lp ℂ 2 (μ.restrict ((fun x => x+u) ⁻¹' A)) :=
    Lp.compMeasurePreservingₗᵢ ℂ _ hm
  refine ⟨(window μ Ω hb hh).comp R.toContinuousLinearMap, fun f => ?_⟩
  have he : ⇑(R f) =ᵐ[μ.restrict ((fun x => x+u) ⁻¹' A)] (fun x => f (x+u)) :=
    Lp.coeFn_compMeasurePreserving f hm
  have h := ae_mono (window_le μ Ω hb hh) he
  refine (windowValue_coe Ω hb hh (R f)).trans ?_
  filter_upwards [(ae_restrict_iff' hb).mp h] with x hx
  by_cases hx' : x ∈ B
  · rw [indicator_of_mem hx', indicator_of_mem hx', hx hx']
  · rw [indicator_of_notMem hx', indicator_of_notMem hx']

/-- Translating a null exceptional set is harmless even if the functions
are only specified up to a.e. equality on A. -/
theorem ae_add_mem [μ.IsAddRightInvariant] {p : E → Prop} (hA : MeasurableSet A) (h : ∀ᵐ x ∂μ.restrict A, p x)
    (u : E) (Ω : Set E) : ∀ᵐ x ∂μ.restrict Ω, x+u ∈ A → p (x+u) := by
  apply ae_restrict_of_ae
  exact (measurePreserving_add_right μ u).quasiMeasurePreserving.ae
    ((ae_restrict_iff' hA).mp h)

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {ι : Type*}

private theorem partial_copies (μ : Measure E) [μ.IsAddRightInvariant] (hA : MeasurableSet A)
    (Ω : Set E) (u : ι → E) (S : ι → H →L[ℂ] Lp ℂ 2 (μ.restrict A)) (F : Finset ι) :
    ∃ T : H →L[ℂ] Lp ℂ 2 (μ.restrict Ω), ∀ y, ∀ᵐ x ∂μ.restrict Ω,
      (∃ i ∈ F, x+u i ∈ A ∧ T y x = S i y (x+u i)) ∨
      ((∀ i ∈ F, x+u i ∉ A) ∧ T y x = 0) := by
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨0, fun y => ?_⟩
    filter_upwards [Lp.coeFn_zero ℂ 2 (μ.restrict Ω)] with x hx
    exact Or.inr ⟨by simp, hx⟩
  | @insert j F _ ih =>
    obtain ⟨T, ht⟩ := ih
    let B := {x | x + u j ∈ A} \ ⋃ i ∈ F, {x | x + u i ∈ A}
    have hb : MeasurableSet B := (hA.preimage (continuous_id.add continuous_const).measurable).diff
      (MeasurableSet.biUnion F.countable_toSet fun i _ =>
        hA.preimage (continuous_id.add continuous_const).measurable)
    obtain ⟨P, hp⟩ := copy_piece μ Ω (u j) hA hb (fun _ hx => hx.1)
    refine ⟨T + P.comp (S j), fun y => ?_⟩
    filter_upwards [ht y, hp (S j y), Lp.coeFn_add (T y) (P (S j y))] with x hx h₁ h₂
    rw [add_apply, ContinuousLinearMap.comp_apply, h₂, Pi.add_apply, h₁]
    rcases hx with ⟨i, hi, hxi, he⟩ | ⟨hn, he⟩
    · have hnot : x ∉ B := fun h => h.2 (mem_iUnion₂.mpr ⟨i, hi, hxi⟩)
      rw [indicator_of_notMem hnot, add_zero]
      exact Or.inl ⟨i, Finset.mem_insert_of_mem hi, hxi, he⟩
    · rw [he, zero_add]
      by_cases h : x + u j ∈ A
      · have hm : x ∈ B := ⟨h, by
          intro h'
          obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp h'
          exact hn i hi hxi⟩
        exact Or.inl ⟨j, Finset.mem_insert_self _ _, h, indicator_of_mem hm _⟩
      · have hnot : x ∉ B := fun hx => h hx.1
        exact Or.inr ⟨by simpa using And.intro h hn, indicator_of_notMem hnot _⟩

/-- A common bounded operator copies from one of finitely many
translated source sheets at almost every target point. -/
theorem finite_copies (μ : Measure E) [μ.IsAddRightInvariant] (hA : MeasurableSet A)
    (u : ι → E) (S : ι → H →L[ℂ] Lp ℂ 2 (μ.restrict A)) (F : Finset ι)
    (hc : ∀ᵐ x ∂μ.restrict Ω, ∃ i ∈ F, x+u i ∈ A) :
    ∃ T : H →L[ℂ] Lp ℂ 2 (μ.restrict Ω), ∀ y, ∀ᵐ x ∂μ.restrict Ω,
      ∃ i ∈ F, x+u i ∈ A ∧ T y x = S i y (x+u i) := by
  obtain ⟨T, ht⟩ := partial_copies μ hA Ω u S F
  refine ⟨T, fun y => ?_⟩
  filter_upwards [ht y, hc] with x hx h
  obtain ⟨i, hi, hm⟩ := h
  exact hx.resolve_right (fun k => k.1 i hi hm)

end KiwiLean.R403.Riesz

