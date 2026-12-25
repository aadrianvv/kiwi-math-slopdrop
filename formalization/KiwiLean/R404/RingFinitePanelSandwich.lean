import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic
/-! # Common deterministic sandwich for every angular perturbation of a finite panel -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set MeasureTheory

theorem finite_panel_sandwich {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (μ : Measure Ω)
    [IsFiniteMeasure μ] (lo hi : I → Set Ω) (ml : ∀ i, MeasurableSet (lo i))
    (mh : ∀ i, MeasurableSet (hi i)) (inc : ∀ i, lo i ⊆ hi i) :
    ∃ B : Set Ω, MeasurableSet B ∧ μ.real B ≤ ∑ i, (μ.real (hi i) - μ.real (lo i)) ∧
      ∀ w ∉ B, ∀ E F : I → Set Ω, (∀ i, lo i ⊆ E i ∧ E i ⊆ hi i) →
        (∀ i, lo i ⊆ F i ∧ F i ⊆ hi i) → ∀ i, (w∈E i ↔ w∈F i) := by
  let B := ⋃ i, hi i \ lo i
  refine ⟨B,MeasurableSet.iUnion (fun i => (mh i).diff (ml i)),?_,?_⟩
  · calc μ.real B ≤ ∑ i, μ.real (hi i \ lo i) := measureReal_iUnion_fintype_le _
         _ = _ := Finset.sum_congr rfl fun i _ => measureReal_sdiff (inc i) (ml i)
  intro w good E F ein fin i
  have inv : w∈hi i → w∈lo i := by
    intro hit
    by_contra miss
    exact good (mem_iUnion.mpr ⟨i,hit,miss⟩)
  exact ⟨fun y => (fin i).1 (inv ((ein i).2 y)),fun y => (ein i).1 (inv ((fin i).2 y))⟩

#print axioms finite_panel_sandwich
end KiwiLean.R404.RingTransfer
