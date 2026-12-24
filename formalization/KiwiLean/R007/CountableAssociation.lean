import KiwiLean.P4b.BlockGrid
import Mathlib.MeasureTheory.Measure.Continuity
/-! Countable, possibly overlapping Gaussian test blocks with arbitrary thresholds.
No regularity of either barrier, or independence of the two test sets, is needed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set Filter MeasureTheory ProbabilityTheory KiwiLean.P4b.Gauss
open scoped ENNReal Topology

theorem countable_association {Ω ι κ T : Type} [MeasurableSpace Ω] [Countable ι] [Countable κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : T → Ω → ℝ} (H : IsGaussianProcess X P)
    (hm : ∀ t, Measurable (X t)) (cen : ∀ t, ∫ w,X t w ∂P=0) (pos : ∀ t u, 0 ≤ cov[X t,X u;P])
    (t : ι → T) (u : κ → T) (b : ι → ℝ) (c : κ → ℝ) :
    P.real {w | ∀ i, X (t i) w ≤ b i} * P.real {w | ∀ j, X (u j) w ≤ c j} ≤
      P.real ({w | ∀ i, X (t i) w ≤ b i} ∩ {w | ∀ j, X (u j) w ≤ c j}) := by
  classical
  let A (s : Finset ι) := {w | ∀ i : s, X (t i) w ≤ b i}
  let B (s : Finset κ) := {w | ∀ i : s, X (u i) w ≤ c i}
  let W (s : Finset ι × Finset κ) := A s.1 ∩ B s.2
  have meas (s : Finset ι × Finset κ) : MeasurableSet (W s) := by
    change MeasurableSet (A s.1 ∩ B s.2)
    apply MeasurableSet.inter <;> simp only [A,B,ofPred_forall]
    · exact MeasurableSet.iInter fun i => measurableSet_le (hm _) measurable_const
    · exact MeasurableSet.iInter fun i => measurableSet_le (hm _) measurable_const
  have dec : Antitone W := by
    rintro r s h w ⟨hl,hr⟩
    exact ⟨fun i => hl ⟨i.val,h.1 i.2⟩,fun j => hr ⟨j.val,h.2 j.2⟩⟩
  have all : (⋂ s, W s) = {w | ∀ i, X (t i) w ≤ b i} ∩ {w | ∀ j, X (u j) w ≤ c j} := by
    ext w
    simp only [mem_iInter,mem_inter_iff,mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨fun i => (h ({i},∅)).1 ⟨i,Finset.mem_singleton_self i⟩,
        fun j => (h (∅,{j})).2 ⟨j,Finset.mem_singleton_self j⟩⟩
    · rintro ⟨h,h'⟩ s
      exact ⟨fun i => h i,fun j => h' j⟩
  have L := tendsto_measure_iInter_atTop (fun s => (meas s).nullMeasurableSet) dec
    ⟨(∅,∅),measure_ne_top P _⟩
  rw [all] at L
  apply ge_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top P _)).comp L)
  apply Eventually.of_forall
  intro s
  have hl : P.real {w | ∀ i, X (t i) w ≤ b i} ≤ P.real (A s.1) :=
    measureReal_mono (fun w h i => h i) (measure_ne_top P _)
  have hr : P.real {w | ∀ j, X (u j) w ≤ c j} ≤ P.real (B s.2) :=
    measureReal_mono (fun w h j => h j) (measure_ne_top P _)
  exact (mul_le_mul hl hr ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans
    (finite_blocks H cen pos (fun i : s.1 => t i) (fun j : s.2 => u j) (fun i => b i) (fun j => c j))

#print axioms countable_association
end KiwiLean.R007.Gaussian
