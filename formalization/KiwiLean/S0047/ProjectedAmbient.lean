import KiwiLean.S0047.ProjectedSectorIdentification
import KiwiLean.S0047.SubrangeTransport

/-! Any true projected constituent lifts to an actual physical exchange-sector
constituent. No injectivity of the mask itself is used. -/
namespace KiwiLean.S0047.Contraction
noncomputable section
open OAI.Saxl
open scoped TensorProduct

attribute [local irreducible] signedMultiplicity compressedMap
theorem CompressedOccurrence.ambient {n e : ℕ} {α μ : YoungDiagram} {a : Tableau n α}
    {t : Tableau n μ} {p : Bool}
    {A : Representation.IntertwiningMap (wordRep n (α.colLen 0 * α.colLen 0)) (wordRep n e)}
    (h : CompressedOccurrence a t p A) : 0 < signedMultiplicity a t p := by
  obtain ⟨f,hf⟩ := h
  apply (signedMultiplicity_pos_iff a t p).mpr
  exact @subrange_support (Equiv.Perm (Fin n)) (Specht a ⊗[ℂ] Specht a) (WordSpace n e) (Specht t)
    _ _ _ _ _ _ _ _ ((spechtRep a).tprod (spechtRep a)) (wordRep n e) (spechtRep t)
    (signedSquare (spechtRep a) p) (compressedMap a p A) _ le_rfl f hf

#print axioms CompressedOccurrence.ambient
end
end KiwiLean.S0047.Contraction
