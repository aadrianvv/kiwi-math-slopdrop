import KiwiLean.R189.NormalizedStable
import KiwiLean.R189.PrimitiveCovolumeProduct
import KiwiLean.R189.MatchedZeroLayer

/-!
# R189 small peels: actual full sublattice floors and dual stability

A non-saturated sublattice cannot have smaller covolume than its
saturation: in the same intrinsic real span, their covolume ratio
is a positive integer index. In determinant one, a primitive plane
of the integral dual has the covolume of the perpendicular primal
intersection, via the actual orthogonal quotient and bidual.
-/

noncomputable section

open MeasureTheory Module Set
open scoped InnerProductSpace
open KiwiLean.R189.StableMinima KiwiLean.R189.NormalizedStable
open KiwiLean.R189.PreimageCovolume KiwiLean.R189.PrimitiveProjection
open KiwiLean.R189.PrimitiveCovolumeProduct KiwiLean.R189.MatchedProjection
open KiwiLean.R189.MatchedZeroLayer KiwiLean.R189.PrimitiveDualLayers
open KiwiLean.R189.GaussianMoment

namespace KiwiLean.R189.StableFullCovolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The floor for every integer submodule, measured in its own
real span. In particular no saturation is assumed in this predicate. -/
def AllSublatticeUnitCovolume (L : Submodule ℤ E) : Prop :=
  ∀ K : Submodule ℤ E, K ≤ L →
    1 ≤ borelCovolume (latticeIn K (Submodule.span ℝ (K : Set E)))

omit [FiniteDimensional ℝ E] in
/-- An arbitrary integer submodule spans its intrinsic real span. -/
theorem latticeIn_realSpan_span_top (K : Submodule ℤ E) :
    let S := Submodule.span ℝ (K : Set E)
    Submodule.span ℝ (latticeIn K S : Set S) = ⊤ := by
  intro S
  have imageEq : S.subtype '' (latticeIn K S : Set S) = (K : Set E) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, Submodule.subset_span hx⟩, hx, rfl⟩
  apply Submodule.map_injective_of_injective S.subtype_injective
  rw [Submodule.map_span, imageEq, Submodule.map_top, Submodule.range_subtype]

/-- A full-rank sublattice in the same Euclidean ambient space has
covolume at least that of the containing lattice. -/
theorem borelCovolume_le_of_le (K L : Submodule ℤ E)
    [DiscreteTopology K] [IsZLattice ℝ K] [DiscreteTopology L] [IsZLattice ℝ L]
    (h : K ≤ L) : borelCovolume L ≤ borelCovolume K := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have posK : 0 < ZLattice.covolume K volume := ZLattice.covolume_pos K volume
  have posL : 0 < ZLattice.covolume L volume := ZLattice.covolume_pos L volume
  have ratio := ZLattice.covolume_div_covolume_eq_relIndex' K L h
  have indexPositive : 0 < K.toAddSubgroup.relIndex L.toAddSubgroup := by
    have : (0 : ℝ) < (K.toAddSubgroup.relIndex L.toAddSubgroup : ℝ) :=
      (div_pos posK posL).trans_eq ratio
    exact_mod_cast this
  have indexOne : (1 : ℝ) ≤ (K.toAddSubgroup.relIndex L.toAddSubgroup : ℝ) := by
    exact_mod_cast (show 1 ≤ K.toAddSubgroup.relIndex L.toAddSubgroup from indexPositive)
  change ZLattice.covolume L volume ≤ ZLattice.covolume K volume
  have ratioOne : 1 ≤ ZLattice.covolume K volume / ZLattice.covolume L volume :=
    ratio.symm ▸ indexOne
  simpa only [one_mul] using (le_div_iff₀ posL).mp ratioOne

/-- Saturate in the same real span and pass from primitive floors to
the all-sublattice floor required by reverse Minkowski. -/
theorem all_sublattice_unit_of_primitive (L : Submodule ℤ E) [DiscreteTopology L]
    (unit : PrimitiveUnitCovolume L) : AllSublatticeUnitCovolume L := by
  intro K included
  let S := Submodule.span ℝ (K : Set E)
  let : DiscreteTopology K := DiscreteTopology.of_subset (inferInstanceAs (DiscreteTopology L))
    (show (K : Set E) ⊆ (L : Set E) from included)
  let : IsZLattice ℝ (latticeIn K S) := ⟨latticeIn_realSpan_span_top K⟩
  have inside : latticeIn K S ≤ latticeIn L S := fun _ hx => included hx
  have full : Submodule.span ℝ (latticeIn L S : Set S) = ⊤ := by
    apply top_unique
    rw [← latticeIn_realSpan_span_top K]
    exact Submodule.span_mono inside
  let P : PrimitivePlane L := ⟨S, full⟩
  let : IsZLattice ℝ (latticeIn L S) := ⟨full⟩
  have lower : 1 ≤ borelCovolume (latticeIn L S) := unit P
  exact lower.trans (borelCovolume_le_of_le (latticeIn K S) (latticeIn L S) inside)

/-- The integral dual of the genuine orthogonal quotient is the
intersection of the old dual with the perpendicular plane. -/
theorem integralDual_quotient_eq_latticeIn (L : Submodule ℤ E) (P : PrimitivePlane L) :
    integralDual (quotientLattice L P) = latticeIn (integralDual L) P.1ᗮ := by
  have pair (y : P.1ᗮ) (x : E) : ⟪y, quotientProjection P x⟫_ℝ = ⟪(y : E), x⟫_ℝ :=
    P.1ᗮ.inner_orthogonalProjectionOnto_eq_of_mem_left y x
  ext y
  change y ∈ integralDual (quotientLattice L P) ↔ (y : E) ∈ integralDual L
  constructor
  · intro contained
    apply mem_integralDual.mpr
    intro x hx
    let q := quotientProjection P x
    have qMem : q ∈ quotientLattice L P := mem_quotientLattice.mpr ⟨x, hx, rfl⟩
    obtain ⟨k, eq⟩ := mem_integralDual.mp contained q qMem
    exact ⟨k, eq.trans (pair y x)⟩
  · intro contained
    apply mem_integralDual.mpr
    intro q hq
    obtain ⟨x, hx, rfl⟩ := mem_quotientLattice.mp hq
    obtain ⟨k, eq⟩ := mem_integralDual.mp contained x hx
    exact ⟨k, eq.trans (pair y x).symm⟩

/-- A determinant-one stable lattice has determinant-one stable
integral dual, in the exact intrinsic covolume formulation. -/
theorem integralDual_primitive_unit (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (detOne : borelCovolume L = 1)
    (unit : PrimitiveUnitCovolume L) :
    borelCovolume (integralDual L) = 1 ∧ PrimitiveUnitCovolume (integralDual L) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let D := integralDual L
  let : DiscreteTopology D := integralDual_discrete L
  let : IsZLattice ℝ D := integralDual_isZLattice L
  have dUnit : ZLattice.covolume D volume = 1 := by
    change ZLattice.covolume (integralDual L) volume = 1
    rw [integralDual_covolume_eq_inv L, show ZLattice.covolume L volume = 1 from detOne, inv_one]
  refine ⟨dUnit, ?_⟩
  intro Q
  let W := Q.1ᗮ
  let C := quotientLattice D Q
  let : MeasurableSpace W := borel W
  let : BorelSpace W := ⟨rfl⟩
  have identification : integralDual C = latticeIn L W := by
    change integralDual (quotientLattice (integralDual L) Q) = _
    rw [integralDual_quotient_eq_latticeIn, integralDual_integralDual L]
  let : DiscreteTopology (integralDual C) := integralDual_discrete C
  let : IsZLattice ℝ (integralDual C) := integralDual_isZLattice C
  have full : Submodule.span ℝ (latticeIn L W : Set W) = ⊤ := by
    rw [← identification]
    exact IsZLattice.span_top (K := ℝ) (L := integralDual C)
  let P : PrimitivePlane L := ⟨W, full⟩
  have complement : primitiveCovolume L P = (quotientCovolume D Q)⁻¹ := by
    change ZLattice.covolume (latticeIn L W) volume = (ZLattice.covolume C volume)⁻¹
    rw [← identification, integralDual_covolume_eq_inv C]
  have product := covolume_eq_primitive_mul_quotient D Q
  rw [dUnit] at product
  have qPos : 0 < quotientCovolume D Q := ZLattice.covolume_pos C volume
  have same : primitiveCovolume D Q = primitiveCovolume L P := by
    rw [complement, ← one_div]
    exact (eq_div_iff qPos.ne').mpr product.symm
  change 1 ≤ primitiveCovolume D Q
  rw [same]
  exact unit P

end KiwiLean.R189.StableFullCovolume
