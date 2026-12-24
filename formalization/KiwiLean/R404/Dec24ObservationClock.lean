import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
/-! Finite-window Skorokhod alignment is independent of the chosen
compatible metric on a compact observation space. In particular it can
be transported from the original separated state to its homeomorphic
raw-test presentation. One keeps the same clocks, not separate clocks
for the two coordinates. -/
noncomputable section
namespace KiwiLean.R404.ObservationClock
open Filter Topology
variable {A B I :Type*} [PseudoMetricSpace A] [PseudoMetricSpace B] [CompactSpace A] [PseudoMetricSpace I]
theorem transfer {h : A→B} (c:Continuous h) (p:ℕ→I→A) (q:I→A) (clk:ℕ→I→I)
    (aligned : ∀ ε>0,∀ᶠ n in atTop,∀ t, dist (clk n t) t < ε ∧ dist (p n (clk n t)) (q t) < ε) :
    ∀ ε>0,∀ᶠ n in atTop,∀ t, dist (clk n t) t < ε ∧ dist (h (p n (clk n t))) (h (q t)) < ε := by
  intro ε pos
  obtain ⟨δ,pδ,δgood⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous c) ε pos
  filter_upwards [aligned (min δ ε) (lt_min pδ pos)] with n a t
  exact ⟨(a t).1.trans_le (min_le_right _ _),δgood ((a t).2.trans_le (min_le_left _ _))⟩
#print axioms transfer
end KiwiLean.R404.ObservationClock
