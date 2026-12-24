import KiwiLean.S0005.CutUnion

/-! S0005. A uniform lower bound passes to the limsup of events. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ}

open Filter
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem limsup_lower {B : ℕ → Set Ω} (m : ∀ n, MeasurableSet (B n)) {c : ℝ} (hc : 0 < c)
    (h : ∀ n, c ≤ μ.real (B n)) : c ≤ μ.real (limsup B atTop) := by
  let T (k : ℕ) := ⋃ i ≥ k, B i
  have ht : Antitone T := by
    intro k j hkj
    exact iUnion₂_mono' (fun i hi => ⟨i,hkj.trans hi,Subset.rfl⟩)
  have mT (k : ℕ) : MeasurableSet (T k) :=
    MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun _ => m i))
  have L : ENNReal.ofReal c ≤ μ (limsup B atTop) := by
    rw [limsup_eq_iInf_iSup_of_nat]
    change ENNReal.ofReal c ≤ μ (⋂ k, T k)
    rw [ht.measure_iInter (fun k => (mT k).nullMeasurableSet) ⟨0,measure_ne_top μ _⟩]
    refine le_iInf fun k => ?_
    have e := ENNReal.ofReal_le_ofReal (h k)
    rw [Measure.real,ENNReal.ofReal_toReal (measure_ne_top μ _)] at e
    exact e.trans (measure_mono (subset_iUnion₂_of_subset k le_rfl Subset.rfl))
  unfold Measure.real
  simpa only [ENNReal.toReal_ofReal hc.le] using ENNReal.toReal_mono (measure_ne_top μ _) L

#print axioms limsup_lower
end KiwiLean.S0005.Cut
