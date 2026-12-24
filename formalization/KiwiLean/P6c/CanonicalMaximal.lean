import KiwiLean.P6c.CoreIsomorphism
import KiwiLean.P6c.StructureExistence
import KiwiLean.P6c.InternalLoss

/-! Any unique canonical class of optimizers gives an iff, by attainment. -/
namespace KiwiLean.P6c
open KiwiLean.P6a
noncomputable section

/-- All posets in one canonical class, including the dual class, have the
same extension count. -/
theorem CanonicalUpToDual.extension_eq {V : Type} [Fintype V] [DecidableEq V]
    [PartialOrder V] {n r : ℕ} {d : Fin r → ℕ} (H : CanonicalUpToDual V n d) :
    extensions V = layerExtensionCount (transposeLayer (canonicalNeighbors n d)) := by
  let _ := layerOrder (transposeLayer (canonicalNeighbors n d))
  rcases H with ⟨⟨f⟩⟩|⟨⟨f⟩⟩
  · exact Structure.extensions_iso f
  · exact (orientation_dual_count V).symm.trans (Structure.extensions_iso f)

namespace Structure

/-- Fix the cardinality, exact comparison count and target profile. It is
enough to prove that every maximizer at these parameters has the target
form. The current poset itself witnesses feasibility. -/
theorem canonical_maximal_iff (V : Type) [Fintype V] [DecidableEq V] [baseOrder : PartialOrder V]
    {r : ℕ} (n : ℕ) (d : Fin r → ℕ)
    (need : ∀ (W : Type) [Fintype W] [DecidableEq W] [PartialOrder W],
      Fintype.card W = Fintype.card V → comparisonCount W = comparisonCount V →
      MaximalAtCount W → CanonicalUpToDual W n d) :
    MaximalAtCount V ↔ CanonicalUpToDual V n d := by
  refine ⟨need V rfl rfl,?_⟩
  intro hv
  obtain ⟨O,ho,hm⟩ := optimizer_exists V (comparisonCount V) ⟨inferInstance,rfl⟩
  have hw := @need V _ _ O rfl ho hm
  have he := (@CanonicalUpToDual.extension_eq V _ _ O n r d hw).trans (@CanonicalUpToDual.extension_eq V _ _ baseOrder n r d hv).symm
  intro W _ _ _ hcard hcount
  exact (hm W hcard (hcount.trans ho.symm)).trans_eq he

#print axioms canonical_maximal_iff
end Structure
end
end KiwiLean.P6c
