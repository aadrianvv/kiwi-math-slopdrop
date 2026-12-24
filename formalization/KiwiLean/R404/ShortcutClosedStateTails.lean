import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.SpecificLimits.Basic

/-! R404: from deterministic bounds along absolutely arbitrary convergent
encoded-state sequences to upper limits of literal event probabilities.
Uses closed tails and Portmanteau, without an almost-sure representation.
The discrete event need not be a quad-state continuity set or even a
function of the state for this lemma. -/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology Classical

namespace KiwiLean.R404

variable {X S : Type*} [PseudoMetricSpace S]

/-- All encoded records of an event from a given mesh index onward,
with their metric closure. -/
def closedStateTail (F : ℕ → X → S) (E : ℕ → Set X) (k : ℕ) : Set S :=
  closure {y | ∃ n ≥ k, ∃ x ∈ E n, F n x = y}

theorem isClosed_closedStateTail (F : ℕ → X → S) (E : ℕ → Set X) (k : ℕ) :
    IsClosed (closedStateTail F E k) := isClosed_closure

theorem antitone_closedStateTail (F : ℕ → X → S) (E : ℕ → Set X) :
    Antitone (closedStateTail F E) := by
  intro i j hij
  apply closure_mono
  rintro y ⟨n, hn, x, hx, rfl⟩
  exact ⟨n, hij.trans hn, x, hx, rfl⟩

theorem event_subset_preimage_closedStateTail (F : ℕ → X → S) (E : ℕ → Set X)
    {k n : ℕ} (hkn : k ≤ n) : E n ⊆ F n ⁻¹' closedStateTail F E k := by
  intro x hx
  exact subset_closure ⟨n, hkn, x, hx, rfl⟩

/-- A point in all closed tails is approached by actual encoded records
at diverging mesh indices, without any compactness hypothesis. -/
theorem iInter_closedStateTail_subset_of_sequence (F : ℕ → X → S) (E : ℕ → Set X) (L : Set S)
    (hseq : ∀ (k : ℕ → ℕ) (x : ℕ → X) (y : S), Tendsto k atTop atTop →
      Tendsto (fun n => F (k n) (x n)) atTop (𝓝 y) →
        (∀ n, x n ∈ E (k n)) → y ∈ L) :
    (⋂ n, closedStateTail F E n) ⊆ L := by
  intro y hy
  have H (n : ℕ) : ∃ k ≥ n, ∃ x ∈ E k, dist (F k x) y < (1/2 : ℝ)^n := by
    have H := (Metric.mem_closure_iff.mp (mem_iInter.mp hy n))
      ((1/2 : ℝ)^n) (by positivity)
    obtain ⟨w, ⟨k, hk, x, hx, rfl⟩, hw⟩ := H
    exact ⟨k, hk, x, hx, by simpa only [dist_comm] using hw⟩
  choose k hk x hx hNear using H
  have hK : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have hR : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine hseq k x y hK (Metric.tendsto_nhds.mpr (fun δ hδ => ?_)) hx
  filter_upwards [hR.eventually_lt_const hδ] with n hn
  exact (hNear n).trans hn

theorem ProbabilityMeasure.eventually_measureReal_closed_lt_of_tendsto
    [MeasurableSpace S] [OpensMeasurableSpace S]
    {νn : ℕ → ProbabilityMeasure S} {ν : ProbabilityMeasure S}
    (hν : Tendsto νn atTop (𝓝 ν)) {C : Set S} (hC : IsClosed C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (νn n : Measure S).real C < (ν : Measure S).real C + ε := by
  let t := (ν : Measure S).real C + ε
  have ht : 0 < t := add_pos_of_nonneg_of_pos measureReal_nonneg hε
  have hlt : (ν : Measure S) C < ENNReal.ofReal t := by
    calc
      _ = ENNReal.ofReal ((ν : Measure S).real C) :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff ht).mpr (lt_add_of_pos_right _ hε)
  have he := eventually_lt_of_limsup_lt
    ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hν hC).trans_lt hlt)
  filter_upwards [he] with n hn
  have H := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hn
  simpa only [← measureReal_def, ENNReal.toReal_ofReal ht.le] using H

/-- Law-level comparison. The limit test is only constrained by what
can be a sequential limit of good encoded records of the discrete test. -/
theorem eventually_measureReal_lt_of_closedStateTail
    [MeasurableSpace X] [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ : ℕ → Measure X) [∀ n, IsFiniteMeasure (μ n)]
    {νn : ℕ → ProbabilityMeasure S} {ν : ProbabilityMeasure S} (hν : Tendsto νn atTop (𝓝 ν))
    (F : ℕ → X → S) (hLaw : ∀ n, MeasurePreserving (F n) (μ n) (νn n : Measure S))
    (E : ℕ → Set X) (L : Set S)
    (hseq : ∀ (k : ℕ → ℕ) (x : ℕ → X) (y : S), Tendsto k atTop atTop →
      Tendsto (fun n => F (k n) (x n)) atTop (𝓝 y) →
        (∀ n, x n ∈ E (k n)) → y ∈ L) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (μ n).real (E n) < (ν : Measure S).real L + ε := by
  let C := closedStateTail F E
  let Ctail := ⋂ n, C n
  have hIncl : Ctail ⊆ L := iInter_closedStateTail_subset_of_sequence F E L hseq
  have hε₂ : 0 < ε/2 := by positivity
  have hC (n : ℕ) : IsClosed (C n) := isClosed_closedStateTail F E n
  have H := tendsto_measure_iInter_atTop
    (μ := (ν : Measure S)) (fun k => (hC k).measurableSet.nullMeasurableSet)
    (antitone_closedStateTail F E)
    (show ∃ i, (ν : Measure S) (C i) ≠ ∞ from ⟨0, measure_ne_top _ _⟩)
  have hReal : Tendsto (fun n => (ν : Measure S).real (C n)) atTop (𝓝 ((ν : Measure S).real Ctail)) :=
    (ENNReal.tendsto_toReal (measure_ne_top (ν : Measure S) Ctail)).comp H
  obtain ⟨k, hk⟩ := (hReal.eventually_lt_const
    (lt_add_of_pos_right ((ν : Measure S).real Ctail) hε₂)).exists
  filter_upwards [eventually_ge_atTop k,
    ProbabilityMeasure.eventually_measureReal_closed_lt_of_tendsto hν (hC k) hε₂] with n hkn hn
  have H' := measureReal_mono (μ := μ n) (event_subset_preimage_closedStateTail F E hkn)
  rw [← map_measureReal_apply (hLaw n).measurable (hC k).measurableSet, (hLaw n).map_eq] at H'
  have hM := measureReal_mono (μ := (ν : Measure S)) hIncl
  linarith only [H', hk, hn, hM]

#print axioms iInter_closedStateTail_subset_of_sequence
#print axioms eventually_measureReal_lt_of_closedStateTail

end KiwiLean.R404
