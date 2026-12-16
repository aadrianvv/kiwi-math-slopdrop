import KiwiLean.R404.CompactDiagonal
import Mathlib.Topology.Instances.Real.Lemmas

/-! Compact families with tests determining the limit converge without
choosing a subsequence. The limiting test values may come from a measure
rather than an a priori density. -/

open Filter Set Function
open scoped Topology

namespace KiwiLean.R404

theorem compact_tendsto_of_test_limits {X I : Type*}
    [TopologicalSpace X] [FirstCountableTopology X]
    (S : Set X) (hS : IsCompact S) (u : ℕ → X) (hu : ∀ n, u n ∈ S)
    (test : I → X → ℝ) (ct : ∀ i, Continuous (test i)) (target : I → ℝ)
    (ht : ∀ i, Tendsto (test i ∘ u) atTop (𝓝 (target i)))
    (sep : ∀ ⦃x y⦄, x ∈ S → y ∈ S → (∀ i, test i x = test i y) → x = y) :
    ∃ x ∈ S, Tendsto u atTop (𝓝 x) ∧ ∀ i, test i x = target i := by
  have identified {x : X} {sub : ℕ → ℕ} (hsub : StrictMono sub)
      (hx : Tendsto (u ∘ sub) atTop (𝓝 x)) (i : I) : test i x = target i := by
    exact tendsto_nhds_unique ((ct i).continuousAt.tendsto.comp hx)
      ((ht i).comp hsub.tendsto_atTop)
  obtain ⟨x, hx, sub, hsub, lim⟩ := hS.tendsto_subseq hu
  have val := identified hsub lim
  refine ⟨x, hx, hS.tendsto_nhds_of_unique_mapClusterPt (.of_forall hu) ?_, val⟩
  intro y hy hc
  obtain ⟨sub, hsub, lim⟩ := hc.tendsto_subseq
  exact sep hy hx (fun i => (identified hsub lim i).trans (val i).symm)

#print axioms compact_tendsto_of_test_limits

end KiwiLean.R404
