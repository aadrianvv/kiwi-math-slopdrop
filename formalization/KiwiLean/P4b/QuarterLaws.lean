import KiwiLean.P4b.QuarterIncrements

/-! Independence for Borel events on continuous increment blocks.
The two origins can coincide or leave a gap; a time shared at the
boundary is never counted as a separate independent observation. -/
namespace KiwiLean.P4b.FBM
open MeasureTheory ProbabilityTheory Set Real
open scoped unitInterval NNReal
noncomputable section

variable (F : FBM (1/2)) {a b T : ℝ} {S V : Set C(I, ℝ)}

private theorem history_product (hb : 0 ≤ b) (hT : 0 ≤ T)
    (G : F.Ω → C(I, ℝ)) (φ : (Iic (⟨b,hb⟩ : ℝ≥0) → ℝ) → I → ℝ) (hm : Measurable φ)
    (he : ∀ ω z, φ (fun t ↦ F.B t.1 ω) z = G ω z)
    (hs : MeasurableSet S) (hv : MeasurableSet V) :
    F.μ.real ((G ⁻¹' S) ∩ (F.future b T ⁻¹' V)) =
      F.μ.real (G ⁻¹' S) * F.μ.real (F.block T ⁻¹' V) := by
  rw [← F.future_law hT hb hv]
  obtain ⟨U,hu,rfl⟩ := path_set hs
  obtain ⟨W,hw,rfl⟩ := path_set hv
  let ψ := fun f : ℝ≥0 → ℝ ↦ fun z ↦ f (stretch hT z)
  have hψ : Measurable ψ := Measurable.of_eval fun z ↦ measurable_pi_apply (stretch hT z)
  have hi := (F.brownian.toIsPreBrownianReal.indepFun_shift ⟨b,hb⟩).symm.comp hm hψ
  have hh : φ ∘ (fun ω (t : Iic (⟨b,hb⟩ : ℝ≥0)) ↦ F.B t.1 ω) =
      fun ω z ↦ G ω z := funext fun ω ↦ funext (he ω)
  change IndepFun (φ ∘ (fun ω (t : Iic (⟨b,hb⟩ : ℝ≥0)) ↦ F.B t.1 ω))
    (fun ω z ↦ F.future b T ω z) F.μ at hi
  rw [hh] at hi
  have hr := congrArg ENNReal.toReal (hi.measure_inter_preimage_eq_mul U W hu hw)
  rw [ENNReal.toReal_mul] at hr
  exact hr

theorem independent_blocks (hT : 0 ≤ T) (ha : T ≤ a) (hb : a ≤ b)
    (hs : MeasurableSet S) (hv : MeasurableSet V) :
    F.μ.real ((F.past a T ⁻¹' S) ∩ (F.future b T ⁻¹' V)) =
      F.μ.real (F.block T ⁻¹' S) * F.μ.real (F.block T ⁻¹' V) := by
  have ha' := hT.trans ha
  have hb' := ha'.trans hb
  let u : Iic (⟨b,hb'⟩ : ℝ≥0) := ⟨⟨a,ha'⟩,hb⟩
  let v : I → Iic (⟨b,hb'⟩ : ℝ≥0) := fun z ↦
    ⟨⟨a-T*z,sub_nonneg.mpr ((stretch_le hT z).trans ha)⟩,
      (sub_le_self a (mul_nonneg hT z.2.1)).trans hb⟩
  rw [← F.past_law hT ha hs]
  exact F.history_product hb' hT _ (fun f z ↦ f u - f (v z))
    (Measurable.of_eval fun z ↦ (measurable_pi_apply u).sub (measurable_pi_apply (v z)))
    (fun _ _ ↦ rfl) hs hv

theorem independent_initial (hb : 0 ≤ b) (hT : 0 ≤ T)
    (hs : MeasurableSet S) (hv : MeasurableSet V) :
    F.μ.real ((F.block b ⁻¹' S) ∩ (F.future b T ⁻¹' V)) =
      F.μ.real (F.block b ⁻¹' S) * F.μ.real (F.block T ⁻¹' V) := by
  let u : I → Iic (⟨b,hb⟩ : ℝ≥0) := fun z ↦ ⟨stretch hb z,stretch_le hb z⟩
  exact F.history_product hb hT _ (fun f z ↦ f (u z))
    (Measurable.of_eval fun z ↦ measurable_pi_apply (u z)) (fun _ _ ↦ rfl) hs hv

#print axioms independent_blocks
#print axioms independent_initial
end
end KiwiLean.P4b.FBM
