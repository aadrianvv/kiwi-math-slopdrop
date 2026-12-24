import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real

/-! A uniformly positive threshold on large portions of a common
measurable set of rows, obtained by two applications of exhaustion. -/
namespace KiwiLean.P4a
open Set MeasureTheory Filter
open scoped Topology
noncomputable section

variable {S : Type} [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]

private theorem large_level (hu : μ ≠ 0) (F : ℕ → Set S) (hm : Monotone F)
    (hc : ∀ᵐ x ∂μ, ∃ n, x ∈ F n) :
    ∃ n, 3 * μ.real univ / 4 < μ.real (F n) := by
  have he : (⋃ n, F n) =ᵐ[μ] (univ : Set S) :=
    hc.mono fun _ hx ↦ propext ⟨fun _ ↦ mem_univ _,fun _ ↦ mem_iUnion.mpr hx⟩
  have ht := tendsto_measure_iUnion_atTop (μ := μ) hm
  rw [measure_congr he] at ht
  have hl : Tendsto (fun n ↦ μ.real (F n)) atTop (𝓝 (μ.real univ)) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp ht
  have hp : 0 < μ.real univ :=
    ENNReal.toReal_pos (Measure.measure_univ_pos.mpr hu).ne' (measure_ne_top μ _)
  exact (hl.eventually (lt_mem_nhds (show 3 * μ.real univ / 4 < μ.real univ by linarith))).exists

theorem large_rows {k : S × S → ℝ} (hm : Measurable k)
    (hp : ∀ᵐ z ∂μ.prod μ, 0 < k z) (hu : μ ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ ∃ E : Set S, MeasurableSet E ∧ 0 < μ.real E ∧
      ∀ x ∈ E, μ.real univ / 2 ≤ μ.real (E ∩ {y | a ≤ k (x,y)}) := by
  let a := fun n : ℕ ↦ 1 / ((n:ℝ)+1)
  let F := fun (x : S) (n : ℕ) ↦ {y | a n ≤ k (x,y)}
  have hF (x : S) : Monotone (F x) := by
    intro i j hij y hy
    exact (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr hij) (1:ℝ))).trans hy
  let E := fun n ↦ {x | 3 * μ.real univ / 4 < μ.real (F x n)}
  have he : Monotone E := fun i j hij x hx ↦ hx.trans_le (measureReal_mono (hF x hij))
  have hc : ∀ᵐ x ∂μ, ∃ n, x ∈ E n := by
    filter_upwards [Measure.ae_ae_of_ae_prod hp] with x hx
    apply large_level hu (F x) (hF x)
    filter_upwards [hx] with y hy
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hy
    exact ⟨n,hn.le⟩
  obtain ⟨n,hn⟩ := large_level hu E he hc
  have hB : MeasurableSet {z | a n ≤ k z} := measurableSet_le measurable_const hm
  have hE : MeasurableSet (E n) :=
    measurableSet_lt measurable_const (measurable_measure_prodMk_left hB).ennreal_toReal
  have hμ : 0 < μ.real univ :=
    ENNReal.toReal_pos (Measure.measure_univ_pos.mpr hu).ne' (measure_ne_top μ _)
  refine ⟨a n,by unfold a; positivity,E n,hE,by linarith,?_⟩
  intro x hx
  change 3 * μ.real univ / 4 < μ.real (F x n) at hx
  change μ.real univ / 2 ≤ μ.real (E n ∩ F x n)
  have heq := measureReal_union_add_inter' (μ := μ) (t := F x n) hE
  have hb := measureReal_mono (μ := μ) (subset_univ (E n ∪ F x n))
  linarith

#print axioms large_rows
end
end KiwiLean.P4a
