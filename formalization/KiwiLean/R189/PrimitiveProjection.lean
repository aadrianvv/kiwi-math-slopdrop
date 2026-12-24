import KiwiLean.R189.StableMinima

/-!
# R189: quotient by an arbitrary primitive lattice plane

The orthogonal quotient in §4 is a genuine lattice. To prove
discreteness, reduce the longitudinal coordinate of every lift into
the fundamental parallelepiped of the entire primitive kernel.
Then bounded quotient points have bounded original lattice lifts.
The restricted map is surjective and its kernel is exactly the
primitive intersection; neither assertion uses a choice of basis.
-/

noncomputable section

open Set Module MeasureTheory
open scoped InnerProductSpace
open KiwiLean.R189.StableMinima

namespace KiwiLean.R189.PrimitiveProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Orthogonal projection to the intrinsic perpendicular space, not
a lower-rank lattice left in its old ambient space. -/
def quotientProjection {L : Submodule ℤ E} (P : PrimitivePlane L) : E →ₗ[ℝ] P.1ᗮ :=
  P.1ᗮ.orthogonalProjectionOnto.toLinearMap

/-- The actual image lattice in the orthogonal quotient. -/
def quotientLattice (L : Submodule ℤ E) (P : PrimitivePlane L) : Submodule ℤ P.1ᗮ :=
  L.map ((quotientProjection P).restrictScalars ℤ)

theorem mem_quotientLattice {L : Submodule ℤ E} {P : PrimitivePlane L} {q : P.1ᗮ} :
    q ∈ quotientLattice L P ↔ ∃ x ∈ L, quotientProjection P x = q :=
  Submodule.mem_map

theorem quotientProjection_eq_zero_iff {L : Submodule ℤ E} (P : PrimitivePlane L) (x : E) :
    quotientProjection P x = 0 ↔ x ∈ P.1 := by
  change P.1ᗮ.orthogonalProjectionOnto x = 0 ↔ _
  rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]

/-- Reduce the component parallel to the primitive plane into its
fundamental parallelepiped. The correction lies in the original
lattice and leaves the quotient point unchanged. -/
theorem exists_uniform_bounded_lifts (L : Submodule ℤ E) [DiscreteTopology L]
    (P : PrimitivePlane L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : quotientLattice L P, ∃ x : L,
      quotientProjection P (x : E) = q.1 ∧ ‖(x : E)‖ ≤ C + ‖q.1‖ := by
  let M := latticeIn L P.1
  let a := Module.finBasis ℤ M
  let b := a.ofZLatticeBasis ℝ M
  refine ⟨∑ i, ‖b i‖, Finset.sum_nonneg (fun _ _ => norm_nonneg _), ?_⟩
  intro q
  obtain ⟨y, yMem, projected⟩ := mem_quotientLattice.mp q.2
  let longitudinal := P.1.orthogonalProjectionOnto y
  let z := ZSpan.floor b longitudinal
  have zIntrinsic : (z : P.1) ∈ M := by
    have spanLe : Submodule.span ℤ (Set.range b) ≤ M := (a.ofZLatticeBasis_span ℝ).le
    exact spanLe z.2
  have zLattice : ((z : P.1) : E) ∈ L := zIntrinsic
  let x : L := ⟨y - ((z : P.1) : E), L.sub_mem yMem zLattice⟩
  have zProjection : quotientProjection P ((z : P.1) : E) = 0 :=
    (quotientProjection_eq_zero_iff P _).mpr (z : P.1).property
  refine ⟨x, ?_, ?_⟩
  · change quotientProjection P (y - ((z : P.1) : E)) = _
    rw [map_sub, projected, zProjection, sub_zero]
  have ySplit : y = (longitudinal : E) + (q.1 : E) := by
    calc
      _ = P.1.starProjection y + P.1ᗮ.starProjection y :=
        (P.1.starProjection_add_starProjection_orthogonal y).symm
      _ = _ := by
        have right : P.1ᗮ.starProjection y = (q.1 : E) :=
          congrArg (fun t : P.1ᗮ => (t : E)) projected
        rw [right]
        rfl
  have xSplit : (x : E) = ((ZSpan.fract b longitudinal : P.1) : E) + (q.1 : E) := by
    change y - ((z : P.1) : E) = _
    rw [ySplit, ZSpan.fract_apply, Submodule.coe_sub]
    change _ = (longitudinal : E) - ((z : P.1) : E) + (q.1 : E)
    abel
  calc
    ‖(x : E)‖ = ‖((ZSpan.fract b longitudinal : P.1) : E) + (q.1 : E)‖ := congrArg norm xSplit
    _ ≤ ‖ZSpan.fract b longitudinal‖ + ‖q.1‖ := norm_add_le _ _
    _ ≤ _ := add_le_add_left (ZSpan.norm_fract_le b longitudinal) _

/-- Every bounded set of quotient points is finite: the bounded lifts
belong to one bounded set of the discrete original lattice. -/
theorem quotient_closedBall_finite (L : Submodule ℤ E) [DiscreteTopology L]
    (P : PrimitivePlane L) (R : ℝ) :
    (Metric.closedBall (0 : P.1ᗮ) R ∩ (quotientLattice L P : Set P.1ᗮ)).Finite := by
  obtain ⟨C, _, lift⟩ := exists_uniform_bounded_lifts L P
  let originalWindow : Set E := Metric.closedBall 0 (C + R) ∩ (L : Set E)
  have originalFinite : originalWindow.Finite := by
    change (Metric.closedBall (0 : E) (C + R) ∩ L.toAddSubgroup).Finite
    let : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall inferInstance
  refine (originalFinite.image (quotientProjection P)).subset ?_
  rintro q ⟨qBall, qMem⟩
  obtain ⟨x, projected, bounded⟩ := lift ⟨q, qMem⟩
  have qNorm : ‖q‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using qBall
  refine ⟨x, ⟨?_, x.2⟩, projected⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact bounded.trans (add_le_add_right qNorm C)

/-- Local finiteness at the origin proves the quotient is discrete. -/
instance quotientLattice_discrete (L : Submodule ℤ E) [DiscreteTopology L]
    (P : PrimitivePlane L) : DiscreteTopology (quotientLattice L P) := by
  let Q := quotientLattice L P
  let K : Set Q := {q | ‖q.1‖ ≤ 1}
  have KP : K.Finite := by
    refine ((quotient_closedBall_finite L P 1).preimage
      (Subtype.val_injective : Function.Injective ((↑) : Q → P.1ᗮ)).injOn).subset ?_
    intro q hq
    exact ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using (show ‖q.1‖ ≤ 1 from hq), q.2⟩
  have ident : Metric.ball (0 : Q) 1 \ (K \ ({0} : Set Q)) = {0} := by
    ext x
    constructor
    · intro hx
      have inside : ‖x.1‖ < 1 := by
        simpa only [Metric.mem_ball, dist_zero_right, ← Submodule.norm_coe] using hx.1
      by_contra notZero
      exact hx.2 ⟨inside.le, notZero⟩
    · rintro rfl
      exact ⟨Metric.mem_ball_self (by norm_num), by simp⟩
  rw [discreteTopology_iff_isOpen_singleton_zero, ← ident]
  exact Metric.isOpen_ball.sdiff (KP.subset Set.sdiff_subset).isClosed

/-- The quotient spans its entire intrinsic Euclidean space: the
ambient lattice spans E and orthogonal projection is onto. -/
instance quotientLattice_isZLattice (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (P : PrimitivePlane L) : IsZLattice ℝ (quotientLattice L P) := by
  constructor
  have eqImage : (quotientLattice L P : Set P.1ᗮ) = quotientProjection P '' (L : Set E) := rfl
  rw [eqImage, ← Submodule.map_span, IsZLattice.span_top (K := ℝ) (L := L),
    Submodule.map_top, LinearMap.range_eq_top]
  intro q
  exact ⟨q, (P.1ᗮ : Submodule ℝ E).orthogonalProjectionOnto_mem_subspace_eq_self q⟩

/-- Literal inclusion of the saturated kernel into the ambient lattice. -/
def includePrimitive (L : Submodule ℤ E) (P : PrimitivePlane L) : latticeIn L P.1 →ₗ[ℤ] L where
  toFun x := ⟨(x.1 : E), x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The restriction of orthogonal projection from L onto its actual image. -/
def projectLattice (L : Submodule ℤ E) (P : PrimitivePlane L) : L →ₗ[ℤ] quotientLattice L P where
  toFun x := ⟨quotientProjection P (x : E), mem_quotientLattice.mpr ⟨x, x.2, rfl⟩⟩
  map_add' x y := Subtype.ext (map_add (quotientProjection P) (x : E) (y : E))
  map_smul' k x := Subtype.ext (map_smul ((quotientProjection P).restrictScalars ℤ) k (x : E))

omit [FiniteDimensional ℝ E] in
theorem includePrimitive_injective (L : Submodule ℤ E) (P : PrimitivePlane L) :
    Function.Injective (includePrimitive L P) :=
  fun _ _ same => Subtype.ext (Subtype.ext (congrArg (fun z : L => (z : E)) same))

theorem projectLattice_surjective (L : Submodule ℤ E) (P : PrimitivePlane L) :
    Function.Surjective (projectLattice L P) := by
  intro q
  obtain ⟨x, xMem, hx⟩ := mem_quotientLattice.mp q.2
  exact ⟨⟨x, xMem⟩, Subtype.ext hx⟩

/-- The kernel consists of all original lattice points in the plane,
not just the integer span of a nonprimitive set of generators. -/
theorem includePrimitive_range_eq_ker (L : Submodule ℤ E) (P : PrimitivePlane L) :
    LinearMap.range (includePrimitive L P) = LinearMap.ker (projectLattice L P) := by
  ext x
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨y, rfl⟩
    exact Subtype.ext ((quotientProjection_eq_zero_iff P _).mpr y.1.2)
  · intro killed
    have projectedZero : quotientProjection P (x : E) = 0 := congrArg Subtype.val killed
    have inPlane := (quotientProjection_eq_zero_iff P (x : E)).mp projectedZero
    exact ⟨⟨⟨x, inPlane⟩, x.2⟩, rfl⟩

end KiwiLean.R189.PrimitiveProjection
