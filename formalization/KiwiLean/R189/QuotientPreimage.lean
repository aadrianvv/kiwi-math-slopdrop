import KiwiLean.R189.PrimitiveProjection

/-!
# R189: the actual primitive preimage of a quotient factor

For a candidate primitive plane Q of the orthogonal quotient by P,
pull the plane back under the genuine projection. The full lattice
intersection with that preimage is again primitive. The restricted
projection onto Q is exact with the original primitive kernel, and
the ranks add. This is the geometric preimage used in PROOF.md §4.
-/

noncomputable section

open Set Module
open scoped InnerProductSpace
open KiwiLean.R189.StableMinima KiwiLean.R189.PrimitiveProjection

namespace KiwiLean.R189.QuotientPreimage

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pull back the real plane, not just a chosen set of integer lifts. -/
def preimagePlane (L : Submodule ℤ E) (P : PrimitivePlane L)
    (Q : PrimitivePlane (quotientLattice L P)) : Submodule ℝ E :=
  Q.1.comap (quotientProjection P)

theorem kernel_le_preimagePlane (L : Submodule ℤ E) (P : PrimitivePlane L)
    (Q : PrimitivePlane (quotientLattice L P)) : P.1 ≤ preimagePlane L P Q := by
  intro x hx
  change quotientProjection P x ∈ Q.1
  rw [(quotientProjection_eq_zero_iff P x).mpr hx]
  exact Q.1.zero_mem

/-- The isometric real inclusion of the kernel into the preimage. -/
def realKernelInclusion (L : Submodule ℤ E) (P : PrimitivePlane L)
    (Q : PrimitivePlane (quotientLattice L P)) : P.1 →ₗ[ℝ] preimagePlane L P Q :=
  Submodule.inclusion (kernel_le_preimagePlane L P Q)

/-- The actual real projection restricted to the real preimage and to
the quotient plane Q as codomain. -/
def realPreimageProjection (L : Submodule ℤ E) (P : PrimitivePlane L)
    (Q : PrimitivePlane (quotientLattice L P)) : preimagePlane L P Q →ₗ[ℝ] Q.1 :=
  ((quotientProjection P).comp (preimagePlane L P Q).subtype).codRestrict Q.1 fun x => x.2

theorem realPreimageProjection_surjective (L : Submodule ℤ E) (P : PrimitivePlane L)
    (Q : PrimitivePlane (quotientLattice L P)) :
    Function.Surjective (realPreimageProjection L P Q) := by
  intro q
  have fixed : quotientProjection P (q.1 : E) = q.1 :=
    (P.1ᗮ : Submodule ℝ E).orthogonalProjectionOnto_mem_subspace_eq_self q.1
  have mem : (q.1 : E) ∈ preimagePlane L P Q := by
    change quotientProjection P (q.1 : E) ∈ Q.1
    exact fixed.symm ▸ q.2
  exact ⟨⟨q.1, mem⟩, Subtype.ext fixed⟩

theorem realKernelInclusion_range_eq_ker (L : Submodule ℤ E) (P : PrimitivePlane L)
    (Q : PrimitivePlane (quotientLattice L P)) :
    LinearMap.range (realKernelInclusion L P Q) = LinearMap.ker (realPreimageProjection L P Q) := by
  ext x
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨y, rfl⟩
    exact Subtype.ext ((quotientProjection_eq_zero_iff P _).mpr y.2)
  · intro killed
    have projectedZero : quotientProjection P (x : E) = 0 :=
      congrArg (fun y : Q.1 => (y : P.1ᗮ)) killed
    have inPlane := (quotientProjection_eq_zero_iff P (x : E)).mp projectedZero
    exact ⟨⟨x, inPlane⟩, rfl⟩

/-- Restriction of the inclusion to the full primitive intersections. -/
def includeInPreimage (L : Submodule ℤ E) (P : PrimitivePlane L)
    (Q : PrimitivePlane (quotientLattice L P)) :
    latticeIn L P.1 →ₗ[ℤ] latticeIn L (preimagePlane L P Q) where
  toFun x := ⟨realKernelInclusion L P Q x.1, x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restriction of the quotient to the full primitive preimage; the
target is the actual saturated quotient-plane lattice. -/
def projectFromPreimage (L : Submodule ℤ E) (P : PrimitivePlane L)
    (Q : PrimitivePlane (quotientLattice L P)) :
    latticeIn L (preimagePlane L P Q) →ₗ[ℤ] latticeIn (quotientLattice L P) Q.1 where
  toFun x := ⟨realPreimageProjection L P Q x.1,
    mem_quotientLattice.mpr ⟨x.1, x.2, rfl⟩⟩
  map_add' x y := Subtype.ext (map_add (realPreimageProjection L P Q) x.1 y.1)
  map_smul' k x := Subtype.ext (map_smul ((realPreimageProjection L P Q).restrictScalars ℤ) k x.1)

theorem includeInPreimage_injective (L : Submodule ℤ E) (P : PrimitivePlane L)
    (Q : PrimitivePlane (quotientLattice L P)) : Function.Injective (includeInPreimage L P Q) :=
  fun _ _ eq => Subtype.ext (Subtype.ext (congrArg (fun z : latticeIn L (preimagePlane L P Q) =>
    (z.1 : E)) eq))

set_option maxHeartbeats 1000000 in
theorem projectFromPreimage_surjective (L : Submodule ℤ E) (P : PrimitivePlane L)
    (Q : PrimitivePlane (quotientLattice L P)) : Function.Surjective (projectFromPreimage L P Q) := by
  intro q
  have inQuotient : (q.1 : P.1ᗮ) ∈ quotientLattice L P := q.2
  have existsLift : ∃ x : E, x ∈ L ∧ quotientProjection P x = (q.1 : P.1ᗮ) :=
    (mem_quotientLattice (L := L) (P := P)).mp inQuotient
  obtain ⟨x, xMem, projected⟩ := existsLift
  have xPreimage : x ∈ preimagePlane L P Q := by
    change quotientProjection P x ∈ Q.1
    exact projected.symm ▸ q.1.2
  let x' : latticeIn L (preimagePlane L P Q) := ⟨⟨x, xPreimage⟩, xMem⟩
  refine ⟨x', ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact projected

theorem includeInPreimage_range_eq_ker (L : Submodule ℤ E) (P : PrimitivePlane L)
    (Q : PrimitivePlane (quotientLattice L P)) :
    LinearMap.range (includeInPreimage L P Q) = LinearMap.ker (projectFromPreimage L P Q) := by
  ext x
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨y, rfl⟩
    exact Subtype.ext (Subtype.ext ((quotientProjection_eq_zero_iff P _).mpr y.1.2))
  · intro killed
    have projectedZero : quotientProjection P (x.1 : E) = 0 :=
      congrArg (fun y : latticeIn (quotientLattice L P) Q.1 => (y.1 : P.1ᗮ)) killed
    have inPlane := (quotientProjection_eq_zero_iff P (x.1 : E)).mp projectedZero
    exact ⟨⟨⟨x.1, inPlane⟩, x.2⟩, rfl⟩

set_option maxHeartbeats 1000000 in
/-- The preimage intersection spans its true preimage plane. Every
projected component is in the image of the span, and every difference
with a chosen lift is in the kernel, which is already in the span. -/
theorem preimagePlane_span_top (L : Submodule ℤ E) (P : PrimitivePlane L)
    (Q : PrimitivePlane (quotientLattice L P)) :
    Submodule.span ℝ (latticeIn L (preimagePlane L P Q) : Set (preimagePlane L P Q)) = ⊤ := by
  let T := preimagePlane L P Q
  let M := latticeIn L T
  let W := Submodule.span ℝ (M : Set T)
  let I := realKernelInclusion L P Q
  let J := realPreimageProjection L P Q
  have kernelIn : LinearMap.range I ≤ W := by
    have imageIn : I '' (latticeIn L P.1 : Set P.1) ⊆ M := by
      rintro _ ⟨x, hx, rfl⟩
      exact hx
    calc
      _ = (⊤ : Submodule ℝ P.1).map I := (Submodule.map_top I).symm
      _ = (Submodule.span ℝ (latticeIn L P.1 : Set P.1)).map I :=
        congrArg (fun S : Submodule ℝ P.1 => S.map I) P.2.symm
      _ = Submodule.span ℝ (I '' (latticeIn L P.1 : Set P.1)) := Submodule.map_span _ _
      _ ≤ _ := Submodule.span_mono imageIn
  have quotientFull : W.map J = ⊤ := by
    have imageEq : J '' (M : Set T) = (latticeIn (quotientLattice L P) Q.1 : Set Q.1) := by
      ext q
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (projectFromPreimage L P Q ⟨x, hx⟩).2
      · intro hq
        obtain ⟨x, hx⟩ := projectFromPreimage_surjective L P Q ⟨q, hq⟩
        exact ⟨x.1, x.2, congrArg Subtype.val hx⟩
    change (Submodule.span ℝ (M : Set T)).map J = ⊤
    rw [Submodule.map_span, imageEq, Q.2]
  apply top_unique
  intro x _
  have projected : J x ∈ W.map J := by rw [quotientFull]; trivial
  obtain ⟨w, wIn, equalProjection⟩ := Submodule.mem_map.mp projected
  have diffKer : x - w ∈ LinearMap.ker J :=
    LinearMap.mem_ker.mpr ((map_sub J x w).trans (sub_eq_zero.mpr equalProjection.symm))
  have diffIn : x - w ∈ W := by
    apply kernelIn
    change x - w ∈ LinearMap.range (realKernelInclusion L P Q)
    rw [realKernelInclusion_range_eq_ker]
    exact diffKer
  change x ∈ W
  have sumIn := W.add_mem diffIn wIn
  rw [sub_add_cancel] at sumIn
  exact sumIn

/-- The saturated preimage as a genuine primitive plane of L. -/
def preimagePrimitive (L : Submodule ℤ E) (P : PrimitivePlane L)
    (Q : PrimitivePlane (quotientLattice L P)) : PrimitivePlane L :=
  ⟨preimagePlane L P Q, preimagePlane_span_top L P Q⟩

/-- Rank adds at the actual preimage, including degenerate ranks. -/
theorem preimagePlane_finrank (L : Submodule ℤ E) (P : PrimitivePlane L)
    (Q : PrimitivePlane (quotientLattice L P)) :
    finrank ℝ (preimagePlane L P Q) = finrank ℝ P.1 + finrank ℝ Q.1 := by
  let I := realKernelInclusion L P Q
  let J := realPreimageProjection L P Q
  have full : LinearMap.range J = ⊤ :=
    LinearMap.range_eq_top.mpr (realPreimageProjection_surjective L P Q)
  have e := LinearEquiv.ofInjective I (Submodule.inclusion_injective _)
  have dims := J.finrank_range_add_finrank_ker
  rw [full, finrank_top, ← realKernelInclusion_range_eq_ker, ← e.finrank_eq, Nat.add_comm] at dims
  exact dims.symm

end KiwiLean.R189.QuotientPreimage
