import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Real

/-! R404 SHORTCUTS §5: a pathwise eventually correct comparison on a
coupling yields a finite-measure bound on indicator disagreement.
The error paid for arbitrary exceptional sets is kept separate from
the event of a changed target radius. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology symmDiff

namespace KiwiLean.R404

theorem tendsto_measureReal_of_ae_eventually_notMem
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (A : ℕ → Set X) (hMeas : ∀ n, MeasurableSet (A n))
    (hGone : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ A n) :
    Tendsto (fun n => μ.real (A n)) atTop (𝓝 0) := by
  let T (k : ℕ) := ⋃ n : ℕ, ⋃ _ : k ≤ n, A n
  have hTM (k : ℕ) : MeasurableSet (T k) :=
    MeasurableSet.iUnion (fun n => MeasurableSet.iUnion (fun _ : k ≤ n => hMeas n))
  have hT : Antitone T := by
    intro i j hij x hx
    obtain ⟨n,hjn,hn⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨n,hij.trans hjn,hn⟩
  have hNull : μ (⋂ k, T k) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hGone] with x hx
    obtain ⟨k,hk⟩ := eventually_atTop.1 hx
    intro H
    obtain ⟨n,hkn,hn⟩ := mem_iUnion₂.mp (mem_iInter.mp H k)
    exact hk n hkn hn
  have hμT := tendsto_measure_iInter_atTop (fun k => (hTM k).nullMeasurableSet) hT
    (show ∃ i, μ (T i) ≠ ∞ from ⟨0,measure_ne_top μ _⟩)
  rw [hNull] at hμT
  have hLim : Tendsto (fun n => μ.real (T n)) atTop (𝓝 0) := by
    simpa only [measureReal_def,ENNReal.toReal_zero,Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hμT
  exact squeeze_zero (fun _ => measureReal_nonneg)
    (fun n => measureReal_mono (fun _ h => mem_iUnion₂.mpr ⟨n,le_rfl,h⟩) (measure_ne_top μ _)) hLim

theorem eventually_measureReal_symmDiff_le_of_pathwise_comparison
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (E F Bad : ℕ → Set X) (L Lplus : Set X) {ε outside : ℝ}
    (hE : ∀ n, MeasurableSet (E n)) (hF : ∀ n, MeasurableSet (F n))
    (hBad : ∀ n, MeasurableSet (Bad n)) (hL : MeasurableSet L) (hPlus : MeasurableSet Lplus)
    (hBudget : ∀ᶠ n in atTop, μ.real (Bad n) ≤ ε)
    (hOutside : ∀ᶠ n in atTop, μ.real (E n \ F n) ≤ outside)
    (hLower : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ L → x ∈ E n)
    (hUpper : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ F n → x ∈ Lplus ∨ x ∈ Bad n)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, μ.real (E n ∆ L) ≤ ε+outside+μ.real (Lplus \ L)+δ := by
  have hLow : Tendsto (fun n => μ.real (L \ E n)) atTop (𝓝 0) := by
    apply tendsto_measureReal_of_ae_eventually_notMem μ _ (fun n => hL.diff (hE n))
    filter_upwards [hLower] with x hx
    exact hx.mono (fun n h hDiff => hDiff.2 (h hDiff.1))
  have hUp : Tendsto (fun n => μ.real (F n \ (Lplus ∪ Bad n))) atTop (𝓝 0) := by
    apply tendsto_measureReal_of_ae_eventually_notMem μ _ (fun n => (hF n).diff (hPlus.union (hBad n)))
    filter_upwards [hUpper] with x hx
    exact hx.mono (fun n h hDiff => hDiff.2 (h hDiff.1))
  have hLow' : ∀ᶠ n in atTop, μ.real (L \ E n) < δ/2 := hLow (Iio_mem_nhds (half_pos hδ))
  have hUp' : ∀ᶠ n in atTop, μ.real (F n \ (Lplus ∪ Bad n)) < δ/2 := hUp (Iio_mem_nhds (half_pos hδ))
  filter_upwards [hLow',hUp',hBudget,hOutside] with n hl hu hb ho
  have hSub : E n ∆ L ⊆
      (L \ E n) ∪ ((E n \ F n) ∪ ((Lplus \ L) ∪ (Bad n ∪ (F n \ (Lplus ∪ Bad n))))) := by
    intro x h
    rcases h with h|h
    · by_cases hf : x ∈ F n
      · by_cases hPlus' : x ∈ Lplus
        · exact Or.inr (Or.inr (Or.inl ⟨hPlus',h.2⟩))
        · by_cases hBad' : x ∈ Bad n
          · exact Or.inr (Or.inr (Or.inr (Or.inl hBad')))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hf,fun h => h.elim hPlus' hBad'⟩)))
      · exact Or.inr (Or.inl ⟨h.1,hf⟩)
    · exact Or.inl h
  calc
    _ ≤ μ.real _ := measureReal_mono hSub
    _ ≤ μ.real (L \ E n) +
        (μ.real (E n \ F n)+(μ.real (Lplus \ L)+(μ.real (Bad n)+μ.real (F n \ (Lplus ∪ Bad n))))) := by
      refine (measureReal_union_le _ _).trans (add_le_add_right ?_ _)
      refine (measureReal_union_le _ _).trans (add_le_add_right ?_ _)
      exact (measureReal_union_le _ _).trans (add_le_add_right (measureReal_union_le _ _) _)
    _ ≤ _ := by linarith only [hl,hu,hb,ho]

#print axioms tendsto_measureReal_of_ae_eventually_notMem
#print axioms eventually_measureReal_symmDiff_le_of_pathwise_comparison

end KiwiLean.R404
