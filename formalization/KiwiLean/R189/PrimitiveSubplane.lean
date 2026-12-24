import KiwiLean.R189.PreimageCovolume

/-!
# R189: primitive subplanes of the chosen stable factor

The primitive factor is an actual lattice in its own real span.
A primitive subplane of that intrinsic lattice is also primitive in
the original lattice after inclusion. In the inherited Euclidean
metric its rank and covolume are unchanged. Thus the global minimum
slope supplies the needed internal lower bounds on primitive
sublattice determinants.
-/

noncomputable section

open Set Module
open KiwiLean.R189.StableMinima KiwiLean.R189.MinimumSlope
open KiwiLean.R189.PreimageCovolume

namespace KiwiLean.R189.PrimitiveSubplane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (L : Submodule ℤ E) (P : PrimitivePlane L) (Q : PrimitivePlane (latticeIn L P.1))

/-- The intrinsic subplane Q viewed as a subspace of the original
Euclidean ambient space. -/
def embeddedPlane : Submodule ℝ E := Q.1.map P.1.subtype

/-- The inclusion is a surjective isometry onto its range. -/
def embeddedPlaneIso : Q.1 ≃ₗᵢ[ℝ] embeddedPlane L P Q := by
  let liftMap : Q.1 →ₗᵢ[ℝ] embeddedPlane L P Q :=
    { toLinearMap := (P.1.subtype.comp Q.1.subtype).codRestrict _
        (fun q => Submodule.mem_map_of_mem q.2)
      norm_map' := fun _ => rfl }
  apply LinearIsometryEquiv.ofSurjective liftMap
  intro x
  obtain ⟨q, qMem, eq⟩ := Submodule.mem_map.mp x.2
  exact ⟨⟨q, qMem⟩, Subtype.ext eq⟩

/-- The two descriptions impose the same saturated lattice
intersection, pointwise under the canonical isometry. -/
theorem embeddedPlane_lattice_comap :
    latticeIn L (embeddedPlane L P Q) =
      ZLattice.comap ℝ (latticeIn (latticeIn L P.1) Q.1)
        (embeddedPlaneIso L P Q).symm.toContinuousLinearEquiv.toLinearMap := by
  ext x
  change (x : E) ∈ L ↔ (((embeddedPlaneIso L P Q).symm x : Q.1) : E) ∈ L
  have equal : (((embeddedPlaneIso L P Q).symm x : Q.1) : E) = (x : E) :=
    congrArg (fun y : embeddedPlane L P Q => (y : E)) ((embeddedPlaneIso L P Q).apply_symm_apply x)
  rw [equal]

/-- The nested primitive plane stays primitive in the original lattice. -/
def embeddedPrimitive [DiscreteTopology L] : PrimitivePlane L := by
  refine ⟨embeddedPlane L P Q, ?_⟩
  rw [embeddedPlane_lattice_comap L P Q]
  exact IsZLattice.span_top (K := ℝ) (L := ZLattice.comap ℝ (latticeIn (latticeIn L P.1) Q.1)
    (embeddedPlaneIso L P Q).symm.toContinuousLinearEquiv.toLinearMap)

theorem embeddedPrimitive_finrank [DiscreteTopology L] :
    finrank ℝ (embeddedPrimitive L P Q).1 = finrank ℝ Q.1 :=
  (embeddedPlaneIso L P Q).symm.toLinearEquiv.finrank_eq

variable [FiniteDimensional ℝ E]

theorem embeddedPrimitive_covolume [DiscreteTopology L] :
    primitiveCovolume L (embeddedPrimitive L P Q) = primitiveCovolume (latticeIn L P.1) Q := by
  change borelCovolume (latticeIn L (embeddedPlane L P Q)) =
    borelCovolume (latticeIn (latticeIn L P.1) Q.1)
  rw [embeddedPlane_lattice_comap L P Q]
  exact covolume_comap_borel_isometry (F := embeddedPlane L P Q) (G := Q.1)
    (latticeIn (latticeIn L P.1) Q.1) (embeddedPlaneIso L P Q).symm

/-- Quantitative internal stability of a globally minimum-slope
factor on all nonzero primitive subplanes, in the unscaled form. -/
theorem minimumSlope_pow_le_subplane_covolume [DiscreteTopology L]
    (qPositive : 0 < finrank ℝ Q.1)
    (minimum : ∀ R : PrimitivePlane L, 0 < finrank ℝ R.1 →
      normalizedSlope L P ≤ normalizedSlope L R) :
    normalizedSlope L P ^ finrank ℝ Q.1 ≤ primitiveCovolume (latticeIn L P.1) Q := by
  let R := embeddedPrimitive L P Q
  have rank : finrank ℝ R.1 = finrank ℝ Q.1 := embeddedPrimitive_finrank L P Q
  have covolumeEq : primitiveCovolume L R = primitiveCovolume (latticeIn L P.1) Q :=
    embeddedPrimitive_covolume L P Q
  have rPositive : 0 < finrank ℝ R.1 := rank.symm ▸ qPositive
  have bound := slope_power_le_covolume L rPositive (minimum R rPositive)
  rwa [rank, covolumeEq] at bound

end KiwiLean.R189.PrimitiveSubplane
