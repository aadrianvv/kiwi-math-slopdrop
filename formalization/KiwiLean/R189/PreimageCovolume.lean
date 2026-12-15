import KiwiLean.R189.QuotientPreimage
import KiwiLean.R189.PrimitiveCovolumeProduct
import KiwiLean.R189.MinimumSlope

/-!
# R189: exact preimage covolume and ordered minimum slopes

The preimage of a primitive quotient plane is primitive. Its own
orthogonal decomposition identifies its kernel with P and its
perpendicular quotient with Q, both by actual Euclidean isometries.
The covolume product therefore survives transport. The minimum-slope
inequality applied to the preimage cancels the factor at the first
rank and yields the claimed nondecreasing slope in the quotient.
-/

noncomputable section

open Set Module MeasureTheory
open scoped InnerProductSpace
open KiwiLean.R189.StableMinima KiwiLean.R189.MinimumSlope
open KiwiLean.R189.PrimitiveProjection KiwiLean.R189.PrimitiveCovolumeProduct
open KiwiLean.R189.QuotientPreimage

namespace KiwiLean.R189.PreimageCovolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : Submodule ℤ E) (P : PrimitivePlane L) (Q : PrimitivePlane (quotientLattice L P))

/-- The kernel as a real subspace of the actual preimage. -/
def innerKernel : Submodule ℝ (preimagePlane L P Q) := LinearMap.range (realKernelInclusion L P Q)

/-- The original primitive plane maps isometrically onto the kernel
inside the preimage. -/
def kernelIso : P.1 ≃ₗᵢ[ℝ] innerKernel L P Q := by
  let liftMap : P.1 →ₗᵢ[ℝ] innerKernel L P Q :=
    { toLinearMap := (realKernelInclusion L P Q).codRestrict _ (LinearMap.mem_range_self _)
      norm_map' := fun _ => rfl }
  apply LinearIsometryEquiv.ofSurjective liftMap
  intro x
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp x.2
  exact ⟨y, Subtype.ext hy⟩

/-- The canonical orthogonal lift of Q is its inclusion in the
ambient Euclidean space, with codomain restricted to the preimage. -/
def orthogonalLift : Q.1 →ₗ[ℝ] preimagePlane L P Q :=
  ((P.1ᗮ : Submodule ℝ E).subtype.comp Q.1.subtype).codRestrict _ fun q => by
    change quotientProjection P (q.1 : E) ∈ Q.1
    have fixed : quotientProjection P (q.1 : E) = q.1 :=
      (P.1ᗮ : Submodule ℝ E).orthogonalProjectionOnto_mem_subspace_eq_self q.1
    exact fixed.symm ▸ q.2

theorem realPreimageProjection_orthogonalLift (q : Q.1) :
    realPreimageProjection L P Q (orthogonalLift L P Q q) = q :=
  Subtype.ext ((P.1ᗮ : Submodule ℝ E).orthogonalProjectionOnto_mem_subspace_eq_self q.1)

theorem orthogonalLift_mem_orthogonal (q : Q.1) :
    orthogonalLift L P Q q ∈ (innerKernel L P Q)ᗮ := by
  apply (Submodule.mem_orthogonal _ _).mpr
  intro x xKernel
  obtain ⟨p, rfl⟩ := LinearMap.mem_range.mp xKernel
  change ⟪(p : E), (q.1 : E)⟫_ℝ = 0
  exact (Submodule.mem_orthogonal P.1 _).mp q.1.2 p p.2

/-- Every vector in the perpendicular complement of the kernel comes
from a unique Q vector, with its original Euclidean norm. -/
def quotientIso : Q.1 ≃ₗᵢ[ℝ] (innerKernel L P Q)ᗮ := by
  let liftMap : Q.1 →ₗᵢ[ℝ] (innerKernel L P Q)ᗮ :=
    { toLinearMap := (orthogonalLift L P Q).codRestrict _ (orthogonalLift_mem_orthogonal L P Q)
      norm_map' := fun _ => rfl }
  apply LinearIsometryEquiv.ofSurjective liftMap
  intro x
  let q := realPreimageProjection L P Q x.1
  let d := x.1 - orthogonalLift L P Q q
  have differenceKernel : d ∈ innerKernel L P Q := by
    rw [innerKernel, realKernelInclusion_range_eq_ker, LinearMap.mem_ker]
    simp only [d, map_sub, realPreimageProjection_orthogonalLift, q, sub_self]
  have differenceOrthogonal : d ∈ (innerKernel L P Q)ᗮ :=
    Submodule.sub_mem _ x.2 (orthogonalLift_mem_orthogonal L P Q q)
  have zero : d ∈ innerKernel L P Q ⊓ (innerKernel L P Q)ᗮ :=
    ⟨differenceKernel, differenceOrthogonal⟩
  rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at zero
  exact ⟨q, Subtype.ext (sub_eq_zero.mp zero).symm⟩

/-- The actual kernel intersection is the isometric image of the
original primitive intersection; the equality is pointwise. -/
theorem innerKernel_lattice_comap :
    latticeIn (latticeIn L (preimagePlane L P Q)) (innerKernel L P Q) =
      ZLattice.comap ℝ (latticeIn L P.1)
        (kernelIso L P Q).symm.toContinuousLinearEquiv.toLinearMap := by
  ext x
  change ((x.1 : preimagePlane L P Q) : E) ∈ L ↔
    (((kernelIso L P Q).symm x : P.1) : E) ∈ L
  have equal :
      (((kernelIso L P Q).symm x : P.1) : E) = ((x.1 : preimagePlane L P Q) : E) :=
    congrArg (fun y : innerKernel L P Q => (y.1 : E)) ((kernelIso L P Q).apply_symm_apply x)
  rw [equal]

/-- Package the kernel as a primitive plane of the preimage lattice. -/
def kernelInsidePreimage [DiscreteTopology L] :
    PrimitivePlane (latticeIn L (preimagePlane L P Q)) := by
  refine ⟨innerKernel L P Q, ?_⟩
  rw [innerKernel_lattice_comap L P Q]
  exact IsZLattice.span_top (K := ℝ) (L := ZLattice.comap ℝ (latticeIn L P.1)
    (kernelIso L P Q).symm.toContinuousLinearEquiv.toLinearMap)

/-- The preimage's own orthogonal projection agrees with the
restriction of the original projection, after the canonical isometry. -/
theorem quotientProjection_kernelInside [DiscreteTopology L] (x : preimagePlane L P Q) :
    quotientProjection (kernelInsidePreimage L P Q) x =
      quotientIso L P Q (realPreimageProjection L P Q x) := by
  let q := realPreimageProjection L P Q x
  let y := orthogonalLift L P Q q
  have differenceKernel : x - y ∈ (kernelInsidePreimage L P Q).1 := by
    change x - y ∈ innerKernel L P Q
    rw [innerKernel, realKernelInclusion_range_eq_ker, LinearMap.mem_ker]
    simp only [y, map_sub, realPreimageProjection_orthogonalLift, q, sub_self]
  have zero := (quotientProjection_eq_zero_iff (kernelInsidePreimage L P Q) (x - y)).mpr differenceKernel
  rw [map_sub] at zero
  have fixed : quotientProjection (kernelInsidePreimage L P Q) y = quotientIso L P Q q :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (quotientIso L P Q q)
  exact (sub_eq_zero.mp zero).trans fixed

set_option maxHeartbeats 1000000 in
/-- Identify the actual lattice of that inner orthogonal quotient
with the primitive quotient-plane lattice. -/
theorem innerQuotient_lattice_comap [DiscreteTopology L] :
    quotientLattice (latticeIn L (preimagePlane L P Q)) (kernelInsidePreimage L P Q) =
      ZLattice.comap ℝ (latticeIn (quotientLattice L P) Q.1)
        (quotientIso L P Q).symm.toContinuousLinearEquiv.toLinearMap := by
  ext z
  constructor
  · intro hz
    obtain ⟨x, xMem, projected⟩ :=
      (mem_quotientLattice (L := latticeIn L (preimagePlane L P Q))
        (P := kernelInsidePreimage L P Q)).mp hz
    have equal : (quotientIso L P Q).symm z = realPreimageProjection L P Q x :=
      (quotientIso L P Q).injective (((quotientIso L P Q).apply_symm_apply z).trans
        (projected.symm.trans (quotientProjection_kernelInside L P Q x)))
    change (quotientIso L P Q).symm z ∈ latticeIn (quotientLattice L P) Q.1
    rw [equal]
    exact (projectFromPreimage L P Q ⟨x, xMem⟩).2
  · intro hz
    have stored : (quotientIso L P Q).symm z ∈ latticeIn (quotientLattice L P) Q.1 := hz
    let target : latticeIn (quotientLattice L P) Q.1 := ⟨(quotientIso L P Q).symm z, stored⟩
    obtain ⟨x, hx⟩ := projectFromPreimage_surjective L P Q target
    refine (mem_quotientLattice (L := latticeIn L (preimagePlane L P Q))
      (P := kernelInsidePreimage L P Q)).mpr ⟨x.1, x.2, ?_⟩
    have equal : realPreimageProjection L P Q x.1 = (quotientIso L P Q).symm z :=
      congrArg (fun w : latticeIn (quotientLattice L P) Q.1 => (w : Q.1)) hx
    have transported : quotientIso L P Q (realPreimageProjection L P Q x.1) = z :=
      (congrArg (fun t : Q.1 => quotientIso L P Q t) equal).trans
        ((quotientIso L P Q).apply_symm_apply z)
    exact (quotientProjection_kernelInside L P Q x.1).trans transported

/-- Euclidean covolume with the intrinsic Borel Haar measure made
explicit, so transports do not borrow an ambient measurable instance. -/
def borelCovolume {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (N : Submodule ℤ F) : ℝ :=
  let _ : MeasurableSpace F := borel F
  let _ : BorelSpace F := ⟨rfl⟩
  ZLattice.covolume N volume

/-- The canonical Euclidean covolume is preserved by an actual linear
isometry, with each intrinsic Borel measure specified separately. -/
theorem covolume_comap_borel_isometry {F G : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (N : Submodule ℤ G) [DiscreteTopology N] [IsZLattice ℝ N] (e : F ≃ₗᵢ[ℝ] G) :
    borelCovolume (ZLattice.comap ℝ N e.toContinuousLinearEquiv.toLinearMap) = borelCovolume N := by
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  exact ZLattice.covolume_comap N volume volume (e := e.toContinuousLinearEquiv) e.measurePreserving

private theorem borelCovolume_eq_primitive_mul_quotient {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (N : Submodule ℤ F) [DiscreteTopology N] [IsZLattice ℝ N] (R : PrimitivePlane N) :
    borelCovolume N = primitiveCovolume N R * quotientCovolume N R := by
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  exact covolume_eq_primitive_mul_quotient N R

set_option maxHeartbeats 1000000 in
/-- The preimage covolume is the product E det(P) from the source,
with both covolumes in the correct intrinsic Euclidean spaces. -/
theorem primitiveCovolume_preimage [DiscreteTopology L] :
    primitiveCovolume L (preimagePrimitive L P Q) =
      primitiveCovolume L P * primitiveCovolume (quotientLattice L P) Q := by
  let T := preimagePlane L P Q
  let M := latticeIn L T
  let K := innerKernel L P Q
  let J := kernelInsidePreimage L P Q
  let : IsZLattice ℝ M := ⟨preimagePlane_span_top L P Q⟩
  have kerVol : primitiveCovolume M J = primitiveCovolume L P := by
    change borelCovolume (latticeIn M K) = borelCovolume (latticeIn L P.1)
    have kerEq : latticeIn M K = _ := innerKernel_lattice_comap L P Q
    have volumePreserved := covolume_comap_borel_isometry (F := K) (G := P.1)
      (latticeIn L P.1) (kernelIso L P Q).symm
    exact (congrArg (fun N : Submodule ℤ K => borelCovolume N) kerEq).trans volumePreserved
  have quotVol : quotientCovolume M J = primitiveCovolume (quotientLattice L P) Q := by
    let U := (innerKernel L P Q)ᗮ
    change borelCovolume (quotientLattice M J) = borelCovolume (latticeIn (quotientLattice L P) Q.1)
    have quotEq : quotientLattice M J = _ := innerQuotient_lattice_comap L P Q
    have volumePreserved := covolume_comap_borel_isometry (F := U) (G := Q.1)
      (latticeIn (quotientLattice L P) Q.1) (quotientIso L P Q).symm
    exact (congrArg (fun N : Submodule ℤ U => borelCovolume N) quotEq).trans volumePreserved
  calc
    _ = borelCovolume M := rfl
    _ = primitiveCovolume M J * quotientCovolume M J := borelCovolume_eq_primitive_mul_quotient M J
    _ = _ := congrArg₂ (· * ·) kerVol quotVol

/-- Successive slopes cannot decrease: if P is a minimum slope
primitive plane of L, every nonzero primitive plane in its actual
quotient has slope at least that of P. -/
theorem normalizedSlope_le_in_quotient [DiscreteTopology L]
    (pPositive : 0 < finrank ℝ P.1) (qPositive : 0 < finrank ℝ Q.1)
    (minimum : ∀ R : PrimitivePlane L, 0 < finrank ℝ R.1 →
      normalizedSlope L P ≤ normalizedSlope L R) :
    normalizedSlope L P ≤ normalizedSlope (quotientLattice L P) Q := by
  let R := preimagePrimitive L P Q
  let a := normalizedSlope L P
  have aPositive : 0 < a := Real.rpow_pos_of_pos (primitiveCovolume_pos L P) _
  have dim : finrank ℝ R.1 = finrank ℝ P.1 + finrank ℝ Q.1 := preimagePlane_finrank L P Q
  have rankPositive : 0 < finrank ℝ R.1 := by omega
  have aBound : a ^ finrank ℝ R.1 ≤ primitiveCovolume L R :=
    slope_power_le_covolume L rankPositive (minimum R rankPositive)
  rw [dim, pow_add, show primitiveCovolume L R =
    primitiveCovolume L P * primitiveCovolume (quotientLattice L P) Q from
      primitiveCovolume_preimage L P Q,
    ← normalizedSlope_pow_eq_covolume L P pPositive] at aBound
  have qPower : a ^ finrank ℝ Q.1 ≤ primitiveCovolume (quotientLattice L P) Q :=
    le_of_mul_le_mul_left aBound (pow_pos aPositive _)
  rw [← normalizedSlope_pow_eq_covolume (quotientLattice L P) Q qPositive] at qPower
  exact le_of_pow_le_pow_left₀ qPositive.ne'
    (Real.rpow_nonneg (primitiveCovolume_pos (quotientLattice L P) Q).le _) qPower

end KiwiLean.R189.PreimageCovolume
