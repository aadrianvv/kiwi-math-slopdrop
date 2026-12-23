import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! Genuine Hausdorff-cover estimates, for the depth cylinders of a tree.
The index set of cylinders can depend on depth. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology MeasureTheory
noncomputable section

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {ι : ℕ → Type*} [∀ n, Countable (ι n)]

/-- Rays present in a family of selected cones infinitely often. -/
def frequentCover (C : ∀ n, ι n → Set X) : Set X :=
  ⋂ N : ℕ, ⋃ k : ℕ, ⋃ i : ι (k+N), C (k+N) i

/-- Rays present in a family of selected cones eventually at every depth. -/
def eventualCover (C : ∀ n, ι n → Set X) : Set X :=
  ⋃ N : ℕ, ⋂ k : ℕ, ⋃ i : ι (k+N), C (k+N) i

omit [EMetricSpace X] [BorelSpace X] in
theorem measurable_frequentCover (C : ∀ n, ι n → Set X) (h : ∀ n i, MeasurableSet (C n i)) :
    MeasurableSet (frequentCover C) :=
  MeasurableSet.iInter fun N => MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun i => h (k+N) i

omit [EMetricSpace X] [BorelSpace X] in
theorem measurable_eventualCover (C : ∀ n, ι n → Set X) (h : ∀ n i, MeasurableSet (C n i)) :
    MeasurableSet (eventualCover C) :=
  MeasurableSet.iUnion fun N => MeasurableSet.iInter fun k => MeasurableSet.iUnion fun i => h (k+N) i

/-- The cylinder limsup has zero Hausdorff measure when the actual cover costs
are summable. This uses coverings of the limsup by whole countable tails. -/
theorem hausdorff_frequentCover_zero (C : ∀ n, ι n → Set X) (d : ℝ)
    (r : ℕ → ℝ≥0∞) (hr : Tendsto r atTop (𝓝 0)) (hrm : Antitone r)
    (hdiam : ∀ n i, Metric.ediam (C n i) ≤ r n)
    (hcost : ∑' n, ∑' i, Metric.ediam (C n i)^d ≠ ∞) :
    μH[d] (frequentCover C) = 0 := by
  let t (N : ℕ) (p : Σ k : ℕ, ι (k+N)) := C (p.1+N) p.2
  have hd : ∀ᶠ N in atTop, ∀ p : Σ k : ℕ, ι (k+N), Metric.ediam (t N p) ≤ r N :=
    Eventually.of_forall fun N p => (hdiam _ _).trans (hrm (Nat.le_add_left N p.1))
  have hs : ∀ᶠ N in atTop, frequentCover C ⊆ ⋃ p : Σ k : ℕ, ι (k+N), t N p := by
    filter_upwards with N x hx
    have H := mem_iInter.mp hx N
    obtain ⟨k,hk⟩ := mem_iUnion.mp H
    obtain ⟨i,hi⟩ := mem_iUnion.mp hk
    exact mem_iUnion.mpr ⟨⟨k,i⟩,hi⟩
  have H := Measure.hausdorffMeasure_le_liminf_tsum d (frequentCover C) r hr t hd hs
  have ht : Tendsto (fun N => ∑' p : Σ k : ℕ, ι (k+N), Metric.ediam (t N p)^d) atTop (𝓝 0) := by
    convert ENNReal.tendsto_sum_nat_add (fun n => ∑' i, Metric.ediam (C n i)^d) hcost using 1
    funext N
    exact ENNReal.tsum_sigma (fun k (i : ι (k+N)) => Metric.ediam (C (k+N) i)^d)
  exact le_antisymm (ht.liminf_eq ▸ H) bot_le

/-- The eventual-good set has zero `d`-Hausdorff measure when the level cover
costs tend to zero. -/
theorem hausdorff_eventualCover_zero (C : ∀ n, ι n → Set X) (d : ℝ)
    (r : ℕ → ℝ≥0∞) (hr : Tendsto r atTop (𝓝 0))
    (hdiam : ∀ n i, Metric.ediam (C n i) ≤ r n)
    (hcost : Tendsto (fun n => ∑' i, Metric.ediam (C n i)^d) atTop (𝓝 0)) :
    μH[d] (eventualCover C) = 0 := by
  have H (N : ℕ) : μH[d] (⋂ k : ℕ, ⋃ i : ι (k+N), C (k+N) i) = 0 := by
    have hc : ∀ᶠ n in atTop, (⋂ k : ℕ, ⋃ i : ι (k+N), C (k+N) i) ⊆ ⋃ i, C n i := by
      filter_upwards [eventually_ge_atTop N] with n hn x hx
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
      have hx' := mem_iInter.mp hx k
      rwa [Nat.add_comm k N] at hx'
    have I := Measure.hausdorffMeasure_le_liminf_tsum d _ r hr C (Eventually.of_forall hdiam) hc
    exact le_antisymm (hcost.liminf_eq ▸ I) bot_le
  unfold eventualCover
  apply le_antisymm _ bot_le
  exact (measure_iUnion_le _).trans (by simp [H])

/-- The upper dimension endpoint: genuine `dimH` of the frequent set. -/
theorem dim_frequentCover_le (C : ∀ n, ι n → Set X) (d : ℝ≥0)
    (r : ℕ → ℝ≥0∞) (hr : Tendsto r atTop (𝓝 0)) (hrm : Antitone r)
    (hdiam : ∀ n i, Metric.ediam (C n i) ≤ r n)
    (hcost : ∑' n, ∑' i, Metric.ediam (C n i)^(d:ℝ) ≠ ∞) :
    dimH (frequentCover C) ≤ d :=
  dimH_le_of_hausdorffMeasure_ne_top (by rw [hausdorff_frequentCover_zero C d r hr hrm hdiam hcost]; exact ENNReal.zero_ne_top)

/-- The upper dimension endpoint: genuine `dimH` of the eventual cover. -/
theorem dim_eventualCover_le (C : ∀ n, ι n → Set X) (d : ℝ≥0)
    (r : ℕ → ℝ≥0∞) (hr : Tendsto r atTop (𝓝 0))
    (hdiam : ∀ n i, Metric.ediam (C n i) ≤ r n)
    (hcost : Tendsto (fun n => ∑' i, Metric.ediam (C n i)^(d:ℝ)) atTop (𝓝 0)) :
    dimH (eventualCover C) ≤ d :=
  dimH_le_of_hausdorffMeasure_ne_top (by rw [hausdorff_eventualCover_zero C d r hr hdiam hcost]; exact ENNReal.zero_ne_top)

#print axioms hausdorff_frequentCover_zero
#print axioms hausdorff_eventualCover_zero
#print axioms dim_frequentCover_le
#print axioms dim_eventualCover_le
end
end KiwiLean.S0012
