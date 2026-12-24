import KiwiLean.P4a.DominatedLaw

/-! Conditional path probabilities and joint transition densities are
both RN derivatives of a restricted push-forward. No independence of
the test events and no absolute continuity of the paths are required. -/
namespace KiwiLean.P4a.Moving
open Filter MeasureTheory Measure Set
open scoped ENNReal symmDiff
noncomputable section

variable {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {μ : Measure E} {Z : Ω → E} {A B C : Set Ω}

def traceLaw (P : Measure Ω) (Z : Ω → E) (A : Set Ω) : Measure E :=
  (P.restrict A).map Z

instance [IsFiniteMeasure P] : IsFiniteMeasure (traceLaw P Z A) := by
  unfold traceLaw
  infer_instance

def density (P : Measure Ω) (Z : Ω → E) (μ : Measure E) (A : Set Ω) (x : E) :=
  ((traceLaw P Z A).rnDeriv μ x).toReal

lemma density_meas : Measurable (density P Z μ A) :=
  (measurable_rnDeriv _ _).ennreal_toReal

lemma traceLaw_apply (hz : Measurable Z) {D : Set E} (hd : MeasurableSet D) :
    traceLaw P Z A D = P (Z ⁻¹' D ∩ A) := by
  rw [traceLaw,Measure.map_apply hz hd,restrict_apply (hz hd)]

lemma traceLaw_le (hz : Measurable Z) : traceLaw P Z A ≤ P.map Z :=
  Measure.map_mono restrict_le_self hz

lemma traceLaw_le_add (hz : Measurable Z) (h : A ⊆ B ∪ C) :
    traceLaw P Z A ≤ traceLaw P Z B + traceLaw P Z C := by
  apply Measure.le_iff.mpr
  intro D hd
  rw [Measure.add_apply,traceLaw_apply hz hd,traceLaw_apply hz hd,traceLaw_apply hz hd]
  refine (measure_mono (inter_subset_inter_right _ h)).trans ?_
  rw [inter_union_distrib_left]
  exact measure_union_le _ _

variable [IsFiniteMeasure P] [IsFiniteMeasure μ]

lemma traceLaw_eq (hz : Measurable Z) (hac : P.map Z ≪ μ) :
    traceLaw P Z A = μ.withDensity (fun x ↦ ENNReal.ofReal (density P Z μ A x)) := by
  refine (withDensity_rnDeriv_eq _ _
    ((absolutelyContinuous_of_le (traceLaw_le hz)).trans hac)).symm.trans ?_
  exact withDensity_congr_ae ((rnDeriv_ne_top _ _).mono fun _ h ↦
    (ENNReal.ofReal_toReal h).symm)

private lemma density_le_add (hz : Measurable Z) (hac : P.map Z ≪ μ) (h : A ⊆ B ∪ C) :
    ∀ᵐ x ∂μ, density P Z μ A x ≤ density P Z μ B x + density P Z μ C x := by
  have he : (traceLaw P Z A).rnDeriv μ ≤ᵐ[μ]
      (traceLaw P Z B + traceLaw P Z C).rnDeriv μ := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_rnDeriv _ _) ?_
    intro D hd _
    have hb : traceLaw P Z B ≪ μ := (absolutelyContinuous_of_le (traceLaw_le hz)).trans hac
    have hc : traceLaw P Z C ≪ μ := (absolutelyContinuous_of_le (traceLaw_le hz)).trans hac
    rw [setLIntegral_rnDeriv' (hb.add_left hc) hd]
    exact (setLIntegral_rnDeriv_le D).trans (traceLaw_le_add hz h D)
  filter_upwards [he,rnDeriv_add (traceLaw P Z B) (traceLaw P Z C) μ,
    rnDeriv_ne_top (traceLaw P Z B) μ,rnDeriv_ne_top (traceLaw P Z C) μ] with x hx hx' hb hc
  rw [hx',Pi.add_apply] at hx
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hb,hc⟩) hx).trans_eq
    (ENNReal.toReal_add hb hc)

theorem density_gap (hz : Measurable Z) (hac : P.map Z ≪ μ) (A B : Set Ω) :
    ∀ᵐ x ∂μ, |density P Z μ A x - density P Z μ B x| ≤ density P Z μ (A ∆ B) x := by
  have h₁ : A ⊆ B ∪ (A ∆ B) := by
    intro x hx
    by_cases h : x ∈ B
    · exact .inl h
    exact .inr (.inl ⟨hx,h⟩)
  have h₂ : B ⊆ A ∪ (A ∆ B) := by
    intro x hx
    by_cases h : x ∈ A
    · exact .inl h
    exact .inr (.inr ⟨hx,h⟩)
  filter_upwards [density_le_add hz hac h₁,density_le_add hz hac h₂] with x hx hy
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms traceLaw_eq
#print axioms density_gap
end
end KiwiLean.P4a.Moving
