import KiwiLean.P4b.ShiftBarrier
import KiwiLean.P4b.GaussianGrid
import KiwiLean.P4b.OrthantEnergy

/-! The countable orthant probabilities of centered Gaussian processes
agree whenever their covariances agree. Different probability spaces
and arbitrary degeneracies, including repeated times, are permitted. -/
namespace KiwiLean.P4a
open Set MeasureTheory ProbabilityTheory Filter KiwiLean.P4b.Gauss
open scoped ENNReal Topology
noncomputable section

variable {ι Ω Ω' : Type*} [Countable ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ι → Ω → ℝ} {Y : ι → Ω' → ℝ}

private theorem finset_limit (P : Measure Ω) [IsProbabilityMeasure P]
    (hm : ∀ i, Measurable (X i)) (b : ι → ℝ) :
    Tendsto (fun s : Finset ι ↦ P {ω | ∀ i : s, X i ω ≤ b i}) atTop
      (𝓝 (P {ω | ∀ i, X i ω ≤ b i})) := by
  classical
  let A (s : Finset ι) := {ω | ∀ i : s, X i ω ≤ b i}
  have ha (s : Finset ι) : MeasurableSet (A s) := by
    simp only [A,ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (hm i) measurable_const
  have hd : Antitone A := by
    intro s t h ω hw i
    exact hw ⟨i,h i.2⟩
  have he : (⋂ s, A s) = {ω | ∀ i, X i ω ≤ b i} := by
    ext ω
    rw [mem_iInter]
    exact ⟨fun h i ↦ h {i} ⟨i,by simp⟩,fun h _ i ↦ h i⟩
  rw [← he]
  exact tendsto_measure_iInter_atTop (fun s ↦ (ha s).nullMeasurableSet) hd
    ⟨∅,measure_ne_top P _⟩

theorem countable_barrier_eq (HX : IsGaussianProcess X P) (HY : IsGaussianProcess Y P')
    (mx : ∀ i, Measurable (X i)) (my : ∀ i, Measurable (Y i))
    (cx : ∀ i, ∫ ω, X i ω ∂P = 0) (cy : ∀ i, ∫ ω, Y i ω ∂P' = 0)
    (hc : ∀ i j, cov[X i,X j;P] = cov[Y i,Y j;P']) (b : ι → ℝ) :
    P {ω | ∀ i, X i ω ≤ b i} = P' {ω | ∀ i, Y i ω ≤ b i} := by
  refine tendsto_nhds_unique ((finset_limit P mx b).congr ?_) (finset_limit P' my b)
  intro s
  let t (i : s) : ι := i
  have hl := centered_grid HX cx hc t
  have hr := centered_grid HY cy (K := fun i j ↦ cov[Y i,Y j;P']) (fun _ _ ↦ rfl) t
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _) (measure_ne_top P' _)).mp
  change Orthant (fun ω i ↦ X (t i) ω) P (b ∘ t) =
    Orthant (fun ω i ↦ Y (t i) ω) P' (b ∘ t)
  rw [orthant_law (gaussian_grid HX t).aemeasurable,orthant_law (gaussian_grid HY t).aemeasurable]
  exact le_antisymm (slepian_barrier hl hr (fun _ ↦ rfl) (fun _ _ ↦ le_rfl) _)
    (slepian_barrier hr hl (fun _ ↦ rfl) (fun _ _ ↦ le_rfl) _)

#print axioms countable_barrier_eq
end
end KiwiLean.P4a
