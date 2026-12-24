import KiwiLean.S0047.EnlargedRawSignedHorizontal
import KiwiLean.S0047.EnlargedAllocationCriterion
/-! Unrestricted *physical* Specht-square word image: an arbitrary linear
subspace test can be checked on the actual polytabloid pairs. This is the
unrestricted version needed for the one-factor twisted flip test. -/
namespace KiwiLean.S0047.Allocation
noncomputable section
open OAI.Saxl KiwiLean.S0047.Contraction Representation
open scoped TensorProduct
variable {n D:ℕ} {α:YoungDiagram}
def physicalRaw (a:Tableau n α)(h:α.colLen 0≤D):
    IntertwiningMap (sqRep a) (wordRep n (D*D)) :=
  (rawAlphabet h).comp (spechtTensorMap a a)

theorem physicalRaw_injective (a:Tableau n α)(h:α.colLen 0≤D):
    Function.Injective (physicalRaw a h) :=by
  intro x y e
  apply spechtTensorMap_injective a a
  apply letterLift_injective (pairLetterMap (Fin.castLE h) (Fin.castLE h))
    (pairLetterMap_injective _ _ (Fin.castLE_injective h) (Fin.castLE_injective h))
  exact e

theorem physicalRaw_atom (a s t:Tableau n α)(h:α.colLen 0≤D):
    physicalRaw a h (atom a s t)=rawAlphabet h (rawPair s t):=by
  unfold physicalRaw atom rawPair spechtTensorMap
  rfl

theorem physicalRaw_atom_words (a s t:Tableau n α)(h:α.colLen 0≤D):
    physicalRaw a h (atom a s t)=wordTensor _ _ _
      (letterLift (Fin.castLE h) (polytabloid s) ⊗ₜ[ℂ] letterLift (Fin.castLE h) (polytabloid t)) :=by
  rw [physicalRaw_atom]
  simp only [rawAlphabet,rawPair,letterLift_wordTensor]

theorem physical_raw_induction (a:Tableau n α)(h:α.colLen 0≤D)
    {Z:Type*} [AddCommGroup Z] [Module ℂ Z] (B:WordSpace n (D*D)→ₗ[ℂ] Z)
    (U:Submodule ℂ Z) (gen:∀s t:Tableau n α,B (physicalRaw a h (atom a s t))∈U)
    {w:WordSpace n (D*D)}(hw:w∈(physicalRaw a h).range): B w∈U:=by
  obtain ⟨z,rfl⟩:=hw
  let Q:=U.mkQ.comp (B.comp (rawAlphabet h).toLinearMap)
  have V:=spechtTensor_linear_ext a a Q (by
    intro s t
    change U.mkQ (B (rawAlphabet h (rawPair s t)))=0
    rw [←physicalRaw_atom a s t h]
    exact (Submodule.Quotient.mk_eq_zero U).mpr (gen s t)) z
  exact (Submodule.Quotient.mk_eq_zero U).mp V

#print axioms physicalRaw_injective
#print axioms physical_raw_induction
end
end KiwiLean.S0047.Allocation
