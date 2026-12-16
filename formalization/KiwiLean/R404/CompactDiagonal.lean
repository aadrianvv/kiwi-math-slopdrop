import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Sequences

/-! R404 §5: one subsequence for countably many compact windows and
difference orders, allowing their function spaces to vary. -/

open Filter Set
open scoped Topology

namespace KiwiLean.R404

theorem compact_diagonal_subseq {ι : Type*} [Countable ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, FirstCountableTopology (X i)]
    (S : ∀ i, Set (X i)) (compact : ∀ i, IsCompact (S i))
    (F : ℕ → ∀ i, X i) (bound : ∀ n i, F n i ∈ S i) :
    ∃ (g : ∀ i, X i) (sub : ℕ → ℕ), StrictMono sub ∧
      (∀ i, g i ∈ S i) ∧ ∀ i, Tendsto (fun n => F (sub n) i) atTop (𝓝 (g i)) := by
  let _ : ∀ i, CompactSpace (S i) := fun i => isCompact_iff_compactSpace.1 (compact i)
  let G (n : ℕ) (i : ι) : S i := ⟨F n i, bound n i⟩
  obtain ⟨g, sub, hsub, lim⟩ := CompactSpace.tendsto_subseq G
  refine ⟨fun i => (g i).1, sub, hsub, fun i => (g i).2, ?_⟩
  intro i
  exact continuous_subtype_val.continuousAt.tendsto.comp (tendsto_pi_nhds.1 lim i)

#print axioms compact_diagonal_subseq

end KiwiLean.R404
