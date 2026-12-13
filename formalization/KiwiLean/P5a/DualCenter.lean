import KiwiLean.P5a.DualMix

/-! Every nonzero-a.s. integrable centered law is a mixture of the
observation gambles. Positive variance is not needed for this step. -/
namespace KiwiLean.P5a.Crossing.Dual
open MeasureTheory ProbabilityTheory Filter Set
noncomputable section

variable {μ : Measure ℝ}

theorem zero_mass [IsFiniteMeasure μ] (hp : ∀ᵐ x ∂μ, 0 < x) (hi : Integrable (fun x ↦ x) μ)
    (he : (∫ x, x ∂μ) = 0) : μ.real univ = 0 := by
  have hh : ∀ᵐ x ∂μ, x = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (hp.mono fun _ h ↦ h.le) hi).mp he
  rw [measureReal_eq_zero_iff,measure_eq_zero_iff_ae_notMem]
  exact (hp.and hh).mono fun _ hw ↦ (hw.1.ne' hw.2).elim

variable [IsProbabilityMeasure μ]

def negPart (μ : Measure ℝ) := (μ.restrict (Iic 0)).map (fun x ↦ -x)
def posPart (μ : Measure ℝ) := μ.restrict (Ioi 0)

instance : IsFiniteMeasure (negPart μ) := by unfold negPart; infer_instance
instance : IsFiniteMeasure (posPart μ) := by unfold posPart; infer_instance

theorem canonical_proposals (hi : Integrable (fun x ↦ x) μ) (hc : (∫ x, x ∂μ) = 0)
    (hz : ∀ᵐ x ∂μ, x ≠ 0) :
    ∃ m : ℝ, Balanced (negPart μ) (posPart μ) m ∧
      singleLaw (biased (negPart μ) (posPart μ) m) = μ := by
  let L := μ.restrict (Iic 0)
  let A := L.map (fun x ↦ -x)
  let B := μ.restrict (Ioi 0)
  let m := ∫ b, b ∂B
  have hL : IsFiniteMeasure L := by unfold L; infer_instance
  have hA : IsFiniteMeasure A := by unfold A; infer_instance
  have hB : IsFiniteMeasure B := by unfold B; infer_instance
  have hn : Measurable (fun x : ℝ ↦ -x) := measurable_neg
  have hsplit : L + B = μ := by
    unfold L B
    rw [← compl_Iic,Measure.restrict_add_restrict_compl measurableSet_Iic]
  have hpart (S : Set ℝ) (hs : MeasurableSet S) :
      A.real ((fun a ↦ -a) ⁻¹' S) + B.real S = μ.real S := by
    have hh : (fun a : ℝ ↦ -a) ⁻¹' ((fun a ↦ -a) ⁻¹' S) = S := by ext; simp
    have he : A.real ((fun a ↦ -a) ⁻¹' S) = L.real S := by
      unfold A
      rw [measureReal_def,Measure.map_apply hn (hs.preimage hn),hh,measureReal_def]
    rw [he,← measureReal_add_apply (measure_ne_top L S) (measure_ne_top B S),hsplit]
  have htotal : A.real univ + B.real univ = 1 := by
    simpa using hpart univ MeasurableSet.univ
  have hleft : ∀ᵐ a ∂A, 0 < a := by
    refine (ae_map_iff (μ := L) (p := fun x ↦ 0 < x) hn.aemeasurable measurableSet_Ioi).mpr ?_
    filter_upwards [ae_restrict_mem (μ := μ) (measurableSet_Iic (a := (0:ℝ))),
      ae_restrict_of_ae (s := Iic 0) hz] with a ha hne
    exact neg_pos.mpr (lt_of_le_of_ne ha hne)
  have hright : ∀ᵐ b ∂B, 0 < b := ae_restrict_mem measurableSet_Ioi
  have hia : Integrable (fun x ↦ x) A :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hn.aemeasurable).mpr
      hi.integrableOn.neg
  have hib : Integrable (fun x ↦ x) B := hi.integrableOn
  have hmean : (∫ a, a ∂A) = m := by
    have hh := integral_add_compl (measurableSet_Iic (a := (0:ℝ))) hi
    rw [compl_Iic,hc] at hh
    change (∫ x, x ∂L) + (∫ x, x ∂B) = 0 at hh
    rw [show (∫ a, a ∂A) = ∫ x, -x ∂L from integral_map hn.aemeasurable
      measurable_id.aestronglyMeasurable,integral_neg]
    unfold m
    linarith
  have hm : 0 < m := by
    have hn' : 0 ≤ m := integral_nonneg_of_ae (hright.mono fun _ h ↦ h.le)
    by_contra! h
    have he := le_antisymm h hn'
    rw [zero_mass hleft hia (hmean.trans he),zero_mass hright hib he] at htotal
    norm_num at htotal
  have h : Balanced A B m := ⟨hm,hleft,hright,hia,hib,hmean,rfl,htotal⟩
  let π := biased A B m
  let : IsProbabilityMeasure π := h.probability
  refine ⟨m,h,?_⟩
  change singleLaw π = μ
  ext S hs
  have he : (singleLaw π).real S = μ.real S := (h.singleLaw_test hs).trans (hpart S hs)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (singleLaw π) S)
    (measure_ne_top μ S)).mp he

theorem proposals (hi : Integrable (fun x ↦ x) μ) (hc : (∫ x, x ∂μ) = 0)
    (hz : ∀ᵐ x ∂μ, x ≠ 0) :
    ∃ π : Measure Proposal, IsProbabilityMeasure π ∧ (∀ᵐ p ∂π, live p) ∧ singleLaw π = μ := by
  obtain ⟨m,h,he⟩ := canonical_proposals hi hc hz
  exact ⟨biased _ _ m,h.probability,h.live_biased,he⟩

#print axioms proposals
end
end KiwiLean.P5a.Crossing.Dual

