import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
/-! # Uniform compact selection preserving a positive inverse modulus -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Metric Filter
open scoped Topology NNReal BoundedContinuousFunction

theorem compact_lipschitz_family {X : Type*} [MetricSpace X] [CompactSpace X]
    (F : ℕ → X →ᵇ ℂ) {K : ℝ≥0} {L B : ℝ}
    (bounded : ∀ i x, ‖F i x‖ ≤ B) (lip : ∀ i, LipschitzWith K (F i))
    (inverse : ∀ i x y, dist x y ≤ L * dist (F i x) (F i y)) :
    ∃ G : X →ᵇ ℂ, ∃ u : ℕ → ℕ, StrictMono u ∧ Tendsto (F ∘ u) atTop (𝓝 G) ∧
      ∀ x y, dist x y ≤ L * dist (G x) (G y) := by
  let A := range F
  have equi : Equicontinuous (fun (f : A) => (f.val : X → ℂ)) := by
    apply UniformEquicontinuous.equicontinuous
    apply LipschitzWith.uniformEquicontinuous _ K
    rintro ⟨_,i,rfl⟩
    exact lip i
  have hc : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (closedBall 0 B) (isCompact_closedBall _ _) A
      (by rintro _ x ⟨i,rfl⟩; simpa only [mem_closedBall,dist_zero_right] using bounded i x) equi
  obtain ⟨G,_,u,mono,t⟩ := hc.tendsto_subseq (fun i => subset_closure (mem_range_self i))
  refine ⟨G,u,mono,t,?_⟩
  intro x y
  have pt (x : X) : Tendsto (fun n => F (u n) x) atTop (𝓝 (G x)) := by
    rw [Metric.tendsto_atTop] at t ⊢
    intro ε ep
    obtain ⟨N,hN⟩ := t ε ep
    exact ⟨N,fun n hn => (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt (hN n hn)⟩
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds
    (tendsto_const_nhds.mul ((pt x).dist (pt y))) (fun n => inverse (u n) x y)

#print axioms compact_lipschitz_family
end KiwiLean.R404.RingTransfer
