import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Normed

/-! K1613, §3: moving-parameter convergence plus the fixed-parameter
lattice approximation implies joint weak continuity. The diagonal mesh
may depend on a single bounded continuous outer test, so no countable
metrization of the space of nested probability laws is needed. -/
noncomputable section
namespace KiwiLean.R404.Shape
open Set Filter MeasureTheory
open scoped ENNReal Topology

theorem continuous_of_testwise_diagonal {X Y : Type*} [TopologicalSpace X] [SequentialSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (Q : X→ProbabilityMeasure Y) (P : X→ℕ→ProbabilityMeasure Y)
    (fixed : ∀ x, Tendsto (P x) atTop (𝓝 (Q x)))
    (moving : ∀ (x : ℕ→X) (y : X) (m : ℕ→ℕ), Tendsto x atTop (𝓝 y) → Tendsto m atTop atTop →
      Tendsto (fun n => P (x n) (m n)) atTop (𝓝 (Q y))) : Continuous Q := by
  apply SeqContinuous.continuous
  intro x y hx
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro φ
  let E (μ : ProbabilityMeasure Y) := ∫ z, φ z ∂(μ:Measure Y)
  have fam (n : ℕ) : ∃ m≥n, |E (P (x n) m)-E (Q (x n))|≤1/((n:ℝ)+1) := by
    have H := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (fixed (x n))) φ
    have hp : 0<1/((n:ℝ)+1) := by positivity
    obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp H _ hp)
    refine ⟨max N n,le_max_right _ _,?_⟩
    have h := hN (max N n) (le_max_left _ _)
    rw [Real.dist_eq] at h
    exact h.le
  choose m hm hclose using fam
  have mt : Tendsto m atTop atTop := tendsto_atTop.2 fun N =>
    (eventually_ge_atTop N).mono (fun n hn => hn.trans (hm n))
  have T := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (moving x y m hx mt)) φ
  have rate : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := by
    have H : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have H2 := tendsto_inv_atTop_zero.comp H
    change Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) at H2
    simpa only [one_div] using H2
  have err : Tendsto (fun n => E (Q (x n))-E (P (x n) (m n))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs,abs_sub_comm]; exact hclose n) rate

  have H := err.add T
  have eq : (fun n => E (Q (x n))-E (P (x n) (m n))+E (P (x n) (m n)))=(fun n => E (Q (x n))) := by
    funext n; ring
  change Tendsto (fun n => E (Q (x n))-E (P (x n) (m n))+E (P (x n) (m n))) atTop (𝓝 (0+E (Q y))) at H
  rw [eq,zero_add] at H
  exact H

#print axioms continuous_of_testwise_diagonal
end KiwiLean.R404.Shape
end
