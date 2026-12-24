import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
/-! The precise oscillation estimate (9.4), Garban--Pete--Schramm,
"The scaling limits of near-critical and dynamical percolation",
Proposition 9.6. Sums of outer probabilities suffice: no measurability
of an uncountable supremum or of the bad events is added as a premise. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter MeasureTheory
open scoped ENNReal Topology
def PublishedOscillation96 {T Z:Type*} [MeasurableSpace T] [PseudoMetricSpace Z]
    (μ:ProbabilityMeasure T) (ev:T→ℝ→Z):Prop :=
  ∀ t:ℝ,∀ α:ℝ,0<α→∃ δ:ℝ,0<δ ∧ (μ:Measure T).real
    {x | ∃s∈Ioo (t-δ) (t+δ),α<dist (ev x t) (ev x s)}<α

/-- At every deterministic parameter, including the critical time, the
realization is almost surely continuous. This is not a simultaneous
continuity assertion at all times. -/
theorem no_fixed_jump_from_gps_96 {T Z:Type*} [MeasurableSpace T] [PseudoMetricSpace Z]
    {μ:ProbabilityMeasure T} {ev:T→ℝ→Z} (H:PublishedOscillation96 μ ev) (t:ℝ) :
    ∀ᵐx ∂(μ:Measure T),ContinuousAt (ev x) t := by
  let e (n:ℕ):ℝ:=(2⁻¹:ℝ)^n
  have ep (n:ℕ):0<e n:=pow_pos (by norm_num) _
  choose δ dp bd using fun n:ℕ=> H t (e n) (ep n)
  let B (n:ℕ):Set T:={x | ∃ s∈Ioo (t-δ n) (t+δ n),e n<dist (ev x t) (ev x s)}
  have low (n:ℕ):(μ:Measure T) (B n)≤(2⁻¹:ℝ≥0∞)^n:=by
    have hh:(μ:Measure T) (B n)<ENNReal.ofReal (e n):=
      (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr (bd n)
    refine hh.le.trans_eq ?_
    dsimp [e]
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos zero_lt_two]
    norm_num
  have summ:(∑' n,(μ:Measure T) (B n))≠∞:=by
    have L: (∑' n,(μ:Measure T) (B n))≤2:=
      (ENNReal.tsum_le_tsum low).trans_eq ENNReal.tsum_geometric_two
    exact (L.trans_lt (by norm_num : (2:ℝ≥0∞)<∞)).ne
  have shrink:Tendsto e atTop (𝓝 0):=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [ae_eventually_notMem summ] with x good
  apply Metric.continuousAt_iff.mpr
  intro ε hp
  obtain ⟨n,ok,small⟩:=(good.and (shrink.eventually_lt_const hp)).exists
  refine ⟨δ n,dp n,fun {s} hst=>?_⟩
  have v:=abs_lt.mp (show |s-t|<δ n by simpa only [Real.dist_eq] using hst)
  have no:¬e n<dist (ev x t) (ev x s):=fun h=>ok ⟨s,⟨by linarith only [v.1],by linarith only [v.2]⟩,h⟩
  rw [dist_comm]
  exact (le_of_not_gt no).trans_lt small

#print axioms no_fixed_jump_from_gps_96
end KiwiLean.R404.Triangular.DiskThreshold
