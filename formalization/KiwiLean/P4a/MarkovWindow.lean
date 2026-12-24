import KiwiLean.P4a.MarkovFuture

/-! Countable-window killing, with arbitrary terminal test and prior
weight. The zero and terminal times may occur among the tested times. -/
namespace KiwiLean.P4a
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section

variable {Ω S ι : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℝ → Ω → S} {g : S → ℝ} [Countable ι]

def window (Z : ℝ → Ω → S) (g : S → ℝ) (q : ι → ℝ) (s : ℝ) : Set Ω :=
  {ω | ∀ i, g (Z (s+q i) ω) ≤ 0}

theorem window_eq {Y : ℝ → Ω → ℝ} (he : ∀ s, Y s =ᵐ[P] g ∘ Z s)
    (q : ι → ℝ) (s : ℝ) :
    window Z g q s =ᵐ[P] {ω | ∀ i, Y (s+q i) ω ≤ 0} := by
  filter_upwards [ae_all_iff.mpr (fun i ↦ he (s+q i))] with ω hω
  exact propext (forall_congr' fun i ↦ by rw [hω i]; rfl)

variable [MeasurableSpace S]

theorem window_meas (hZ : ∀ t, Measurable (Z t)) (hg : Measurable g)
    (q : ι → ℝ) (s : ℝ) : MeasurableSet (window Z g q s) := by
  simp only [window,ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le (hg.comp (hZ _)) measurable_const

variable [Add S] [MeasurableAdd₂ S] [IsProbabilityMeasure P]

theorem MarkovState.killed (hm : MarkovState Z P) (hs : StationaryState Z P)
    (hZ : ∀ t, Measurable (Z t)) (hg : Measurable g)
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) {t : ℝ} (ht : 0 ≤ t)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∃ k : S → ℝ≥0∞, Measurable k ∧ ∀ s : ℝ, ∀ W : Prior S → ℝ≥0∞, Measurable W →
      (∫⁻ ω in window Z g q s, W (prior Z s ω) * f (Z (s+t) ω) ∂P) =
        ∫⁻ ω, W (prior Z s ω) * k (Z s ω) ∂P := by
  let r (i : Option ι) := i.elim t q
  have hr (i : Option ι) : 0 ≤ r i := by cases i; exact ht; exact hq _
  let A := {z : Option ι → S | ∀ i : ι, g (z (some i)) ≤ 0}
  have ha : MeasurableSet A := by
    simp only [A,ofPred_forall]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le (hg.comp (measurable_pi_apply (some i))) measurable_const
  have hF := (hf.comp (measurable_pi_apply (none : Option ι))).indicator ha
  obtain ⟨k,hk,h⟩ := hm.future hs hZ r hr hF
  refine ⟨k,hk,fun s W hW ↦ Eq.trans ?_ (h s W hW)⟩
  rw [← lintegral_indicator (window_meas hZ hg q s)]
  apply lintegral_congr
  intro ω
  by_cases hw : ω ∈ window Z g q s
  · rw [indicator_of_mem hw,indicator_of_mem (show (fun i ↦ Z (s+r i) ω) ∈ A from hw)]
    rfl
  rw [indicator_of_notMem hw,indicator_of_notMem (show (fun i ↦ Z (s+r i) ω) ∉ A from hw),
    mul_zero]

#print axioms window_eq
#print axioms MarkovState.killed
end
end KiwiLean.P4a
