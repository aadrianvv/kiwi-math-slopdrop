import KiwiLean.P4b.QuarterBrownian

/-! Compact-path versions of the forward and backward Brownian increments,
and their Borel laws in the supremum topology. -/
namespace KiwiLean.P4b.FBM
open MeasureTheory ProbabilityTheory Set Real
open scoped unitInterval NNReal
noncomputable section

variable (F : FBM (1/2)) {a T : ℝ}

def past (a T : ℝ) (ω : F.Ω) : C(I, ℝ) :=
  ⟨fun z ↦ F.B a ω - F.B (a-T*z) ω,
    continuous_const.sub ((F.paths ω).comp
      (continuous_const.sub (continuous_const.mul continuous_subtype_val)))⟩

def future (a T : ℝ) (ω : F.Ω) : C(I, ℝ) :=
  ⟨fun z ↦ F.B (a+T*z) ω - F.B a ω,
    ((F.paths ω).comp (continuous_const.add
      (continuous_const.mul continuous_subtype_val))).sub continuous_const⟩

lemma path_set {S : Set C(I, ℝ)} (hS : MeasurableSet S) :
    ∃ V : Set (I → ℝ), MeasurableSet V ∧ (fun f : C(I, ℝ) ↦ (f : I → ℝ)) ⁻¹' V = S := by
  apply MeasurableSpace.measurableSet_comap.mp
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval] at hS
  have hi : ∀ i : I, ((inferInstance : MeasurableSpace ℝ).comap
      (fun b : I → ℝ ↦ b i)).comap (fun f : C(I, ℝ) ↦ (f : I → ℝ)) =
      (inferInstance : MeasurableSpace ℝ).comap (fun f : C(I, ℝ) ↦ f i) :=
    fun _ ↦ MeasurableSpace.comap_comp
  exact (iSup_mono (fun i ↦ (hi i).ge)) _ hS

def stretch (hT : 0 ≤ T) (z : I) : ℝ≥0 := ⟨T*z,mul_nonneg hT z.2.1⟩

lemma stretch_le (hT : 0 ≤ T) (z : I) : (stretch hT z:ℝ) ≤ T :=
  mul_le_of_le_one_right hT z.2.2

private lemma bm_path {X : ℝ≥0 → F.Ω → ℝ} (hx : IsPreBrownianReal X F.μ)
    (hm : ∀ t, Measurable (X t)) (hT : 0 ≤ T)
    {G : F.Ω → C(I, ℝ)} (he : ∀ ω z, G ω z = X (stretch hT z) ω)
    {S : Set C(I, ℝ)} (hS : MeasurableSet S) :
    F.μ.real (G ⁻¹' S) = F.μ.real (F.block T ⁻¹' S) := by
  obtain ⟨V,hV,rfl⟩ := path_set hS
  let r := fun f : ℝ≥0 → ℝ ↦ fun z ↦ f (stretch hT z)
  have hr : Measurable r := Measurable.of_eval fun z ↦ measurable_pi_apply (stretch hT z)
  have hc := congrArg (fun P : Measure (ℝ≥0 → ℝ) ↦ P.real (r ⁻¹' V)) (F.bm_map hx hm)
  rw [map_measureReal_apply (Measurable.of_eval hm) (hr hV),
      map_measureReal_apply (Measurable.of_eval (fun t : ℝ≥0 ↦ F.measurable t)) (hr hV)] at hc
  have hh : (fun f : C(I, ℝ) ↦ (f : I → ℝ)) ∘ G = fun ω z ↦ X (stretch hT z) ω :=
    funext fun ω ↦ funext (he ω)
  rw [← preimage_comp,hh]
  exact hc

theorem past_law (hT : 0 ≤ T) (ha : T ≤ a)
    {S : Set C(I, ℝ)} (hS : MeasurableSet S) :
    F.μ.real (F.past a T ⁻¹' S) = F.μ.real (F.block T ⁻¹' S) := by
  refine F.bm_path (F.reversed_law (hT.trans ha)) ?_ hT ?_ hS
  · intro t
    unfold reversed
    split
    · exact (F.measurable _).sub (F.measurable _)
    · exact F.measurable _
  intro ω z
  rw [reversed,ite_eq_left ((stretch_le hT z).trans ha)]
  rfl

theorem future_law (hT : 0 ≤ T) (ha : 0 ≤ a)
    {S : Set C(I, ℝ)} (hS : MeasurableSet S) :
    F.μ.real (F.future a T ⁻¹' S) = F.μ.real (F.block T ⁻¹' S) :=
  F.bm_path (F.brownian.toIsPreBrownianReal.shift ⟨a,ha⟩)
    (fun _ ↦ (F.measurable _).sub (F.measurable _)) hT (fun _ _ ↦ rfl) hS

#print axioms past_law
#print axioms future_law
end
end KiwiLean.P4b.FBM
