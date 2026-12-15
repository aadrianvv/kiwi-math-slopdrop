import KiwiLean.R189.SharpInitialization

/-!
# R189: transport the reverse-Minkowski interface to coordinate space

A compatible external proof only needs to be called on ordinary
finite-dimensional Euclidean coordinates in Type 0. The finite
orthonormal frame transports actual theta and actual covolumes of all
sublattices. This proves no Gaussian inequality by itself.
-/

noncomputable section

open MeasureTheory Module Set
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeGaussianPoisson
open KiwiLean.R189.StableMinima KiwiLean.R189.NormalizedStable KiwiLean.R189.PreimageCovolume
open KiwiLean.R189.StableFullCovolume KiwiLean.R189.IntrinsicProjection
open KiwiLean.R189.SharpPeelScales KiwiLean.R189.SharpInitialization

namespace KiwiLean.R189.ReverseMinkowskiCoordinates

universe u v

variable {E : Type u} {F : Type v}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The all-sublattice predicate also implies the same floor on every
primitive plane by including its saturated intersection into E. -/
theorem primitive_unit_of_all (L : Submodule ℤ E)
    (all : AllSublatticeUnitCovolume L) : PrimitiveUnitCovolume L := by
  intro P
  let S := P.1
  let K := (latticeIn L S).map (S.subtype.restrictScalars ℤ)
  have included : K ≤ L := by
    rintro x ⟨y, hy, rfl⟩
    exact hy
  have asImage : (K : Set E) = S.subtype '' (latticeIn L S : Set S) := rfl
  have spanK : Submodule.span ℝ (K : Set E) = S := by
    rw [asImage, ← Submodule.map_span, P.2, Submodule.map_top, Submodule.range_subtype]
  have intrinsicEq : latticeIn K S = latticeIn L S := by
    ext x
    exact ⟨fun hx => included hx, fun hx => Submodule.mem_map.mpr ⟨x, hx, rfl⟩⟩
  have bound := all K included
  change 1 ≤ borelCovolume (latticeIn K (Submodule.span ℝ (K : Set E))) at bound
  rw [spanK, intrinsicEq] at bound
  exact bound

/-- Actual lattice transport along the isometric equivalence. -/
def isometricLattice (e : E ≃ₗᵢ[ℝ] F) (L : Submodule ℤ E) : Submodule ℤ F :=
  ZLattice.comap ℝ L e.symm.toContinuousLinearEquiv.toLinearMap

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Theta transport can equally be written using the point map. -/
theorem isometricLattice_eq_map (e : E ≃ₗᵢ[ℝ] F) (L : Submodule ℤ E) :
    isometricLattice e L = L.map (e.toLinearMap.restrictScalars ℤ) := by
  ext y
  constructor
  · intro hy
    exact Submodule.mem_map.mpr ⟨e.symm y, hy, e.apply_symm_apply y⟩
  · rintro ⟨x, hx, rfl⟩
    change e.symm (e x) ∈ L
    rwa [e.symm_apply_apply]

/-- The inverse image of a real plane, written as a map along the
inverse isometry so the restricted equivalence is explicit. -/
def backPlane (e : E ≃ₗᵢ[ℝ] F) (S : Submodule ℝ F) : Submodule ℝ E :=
  S.map e.symm.toLinearMap

def backPlaneIso (e : E ≃ₗᵢ[ℝ] F) (S : Submodule ℝ F) : S ≃ₗᵢ[ℝ] backPlane e S := by
  let liftMap : S →ₗᵢ[ℝ] backPlane e S :=
    { toLinearMap := (e.symm.toLinearMap.comp S.subtype).codRestrict _
        (fun x => Submodule.mem_map_of_mem x.2)
      norm_map' := fun x => e.symm.norm_map (x : F) }
  apply LinearIsometryEquiv.ofSurjective liftMap
  intro x
  obtain ⟨q, qMem, eq⟩ := Submodule.mem_map.mp x.2
  exact ⟨⟨q, qMem⟩, Subtype.ext eq⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Saturated intrinsic lattices are transported by the actual
restricted orthonormal-frame isometry. -/
theorem latticeIn_backPlane (e : E ≃ₗᵢ[ℝ] F) (L : Submodule ℤ E) (S : Submodule ℝ F) :
    latticeIn L (backPlane e S) =
      ZLattice.comap ℝ (latticeIn (isometricLattice e L) S)
        (backPlaneIso e S).symm.toContinuousLinearEquiv.toLinearMap := by
  ext x
  change (x : E) ∈ L ↔ e.symm (((backPlaneIso e S).symm x : S) : F) ∈ L
  have eq : e.symm (((backPlaneIso e S).symm x : S) : F) = (x : E) :=
    congrArg (fun y : backPlane e S => (y : E)) ((backPlaneIso e S).apply_symm_apply x)
  rw [eq]

/-- Primitive floors are preserved by actual isometric transport. -/
theorem primitive_unit_isometric (e : E ≃ₗᵢ[ℝ] F) (L : Submodule ℤ E) [DiscreteTopology L]
    (unit : PrimitiveUnitCovolume L) : PrimitiveUnitCovolume (isometricLattice e L) := by
  let N := isometricLattice e L
  let : DiscreteTopology N :=
    inferInstanceAs (DiscreteTopology (ZLattice.comap ℝ L e.symm.toContinuousLinearEquiv.toLinearMap))
  intro P
  let S := P.1
  let R := backPlane e S
  have full : Submodule.span ℝ (latticeIn L R : Set R) = ⊤ := by
    rw [latticeIn_backPlane e L S]
    exact IsZLattice.span_top (K := ℝ) (L := ZLattice.comap ℝ (latticeIn N S)
      (backPlaneIso e S).symm.toContinuousLinearEquiv.toLinearMap)
  let Q : PrimitivePlane L := ⟨R, full⟩
  have covolumeEq : primitiveCovolume L Q = primitiveCovolume N P := by
    change borelCovolume (latticeIn L R) = borelCovolume (latticeIn N S)
    rw [latticeIn_backPlane e L S]
    exact covolume_comap_borel_isometry (latticeIn N S) (backPlaneIso e S).symm
  exact (unit Q).trans_eq covolumeEq

/-- Coordinate-only external solver, with the real rank fixed by the
ambient Euclidean space. -/
def EuclideanUnitSupplier : Prop :=
  ∀ (r : ℕ), 0 < r →
    ∀ (L : Submodule ℤ (EuclideanSpace ℝ (Fin r))) [DiscreteTopology L] [IsZLattice ℝ L],
      borelCovolume L = 1 → AllSublatticeUnitCovolume L →
        theta L (reverseMinkowskiRadius r) 0 ≤ 3 / 2

/-- A genuine coordinate-only supplier is enough for the full local
universe of the exact initialization interface. -/
theorem unitSupplier_of_euclidean (supplier : EuclideanUnitSupplier) :
    UnitReverseMinkowski.{u} := by
  intro F _ _ _ L _ _ rankPositive detOne all
  let r := finrank ℝ F
  let e := (stdOrthonormalBasis ℝ F).repr
  let N := isometricLattice e L
  let : DiscreteTopology N :=
    inferInstanceAs (DiscreteTopology (ZLattice.comap ℝ L e.symm.toContinuousLinearEquiv.toLinearMap))
  let : IsZLattice ℝ N :=
    inferInstanceAs (IsZLattice ℝ (ZLattice.comap ℝ L e.symm.toContinuousLinearEquiv.toLinearMap))
  have detTransport : borelCovolume N = borelCovolume L :=
    covolume_comap_borel_isometry L e.symm
  have detN : borelCovolume N = 1 := detTransport.trans detOne
  have unitN := primitive_unit_isometric e L (primitive_unit_of_all L all)
  have result := supplier r rankPositive N detN (all_sublattice_unit_of_primitive N unitN)
  have sameTheta : theta L (reverseMinkowskiRadius r) 0 = theta N (reverseMinkowskiRadius r) 0 := by
    rw [theta_isometric_image e.toLinearIsometry L]
    change theta (L.map (e.toLinearMap.restrictScalars ℤ)) (reverseMinkowskiRadius r) 0 =
      theta N (reverseMinkowskiRadius r) 0
    rw [← isometricLattice_eq_map e L]
  exact sameTheta.trans_le result

end KiwiLean.R189.ReverseMinkowskiCoordinates
