import KiwiLean.R189.StableExterior

/-!
# R189: the least covolume in a fixed primitive rank is attained

A primitive plane is a real subspace whose intersection with the
ambient integer lattice spans it. This encodes the saturated
sublattice as an actual intrinsic lattice. For each plane we choose
one integer basis, with no orientation compatibility requirement.
Its exterior representative belongs to the fixed discrete exterior
lattice, has norm exactly the intrinsic covolume, and determines the
plane. The bounded candidates are therefore finite.
-/

noncomputable section

open Set Module MeasureTheory
open KiwiLean.R189.StableExterior

namespace KiwiLean.R189.StableMinima

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The saturated sublattice in a plane, with the plane as its actual
ambient space. It contains every point of L that lies in the plane. -/
def latticeIn (L : Submodule ℤ E) (S : Submodule ℝ E) : Submodule ℤ S :=
  ZLattice.comap ℝ L S.subtype

instance latticeIn_discrete (L : Submodule ℤ E) [DiscreteTopology L] (S : Submodule ℝ E) :
    DiscreteTopology (latticeIn L S) :=
  ZLattice.comap_discreteTopology ℝ L S.subtypeₗᵢ.continuous S.subtypeₗᵢ.injective

/-- A real subspace rational with respect to L, together with the
saturated lattice obtained by intersection, not an arbitrary subgroup. -/
def PrimitivePlane (L : Submodule ℤ E) :=
  {S : Submodule ℝ E // Submodule.span ℝ (latticeIn L S : Set S) = ⊤}

instance primitivePlane_isZLattice (L : Submodule ℤ E) [DiscreteTopology L] (P : PrimitivePlane L) :
    IsZLattice ℝ (latticeIn L P.1) := ⟨P.2⟩

variable [FiniteDimensional ℝ E]

/-- The normalized-Haar covolume in the Euclidean span of the
primitive sublattice. -/
def primitiveCovolume (L : Submodule ℤ E) (P : PrimitivePlane L) : ℝ :=
  let _ : MeasurableSpace P.1 := borel P.1
  let _ : BorelSpace P.1 := ⟨rfl⟩
  ZLattice.covolume (latticeIn L P.1) volume

/-- Primitive lattice planes of one fixed dimension. -/
def PrimitivePlaneOfRank (L : Submodule ℤ E) (r : ℕ) :=
  {P : PrimitivePlane L // finrank ℝ P.1 = r}

/-- Pick the basis with the same finite index type for each plane; no
compatibility of these choices for different planes is needed. -/
def primitiveBasis {L : Submodule ℤ E} [DiscreteTopology L] {r : ℕ}
    (P : PrimitivePlaneOfRank L r) :
    Basis (Fin r) ℤ (latticeIn L P.1.1) :=
  Module.finBasisOfFinrankEq ℤ _ ((ZLattice.rank ℝ (latticeIn L P.1.1)).trans P.2)

/-- An ambient real representative of the basis of the primitive lattice. -/
def primitiveFrame {L : Submodule ℤ E} [DiscreteTopology L] {r : ℕ}
    (P : PrimitivePlaneOfRank L r) (i : Fin r) : E :=
  ((primitiveBasis P i : P.1.1) : E)

theorem primitiveFrame_independent {L : Submodule ℤ E} [DiscreteTopology L] {r : ℕ}
    (P : PrimitivePlaneOfRank L r) : LinearIndependent ℝ (primitiveFrame P) := by
  let S := P.1.1
  let b := (primitiveBasis P).ofZLatticeBasis ℝ (latticeIn L S)
  have equal : primitiveFrame P = S.subtype ∘ b := by
    funext i
    change ((primitiveBasis P i : S) : E) = ((b i : S) : E)
    rw [Basis.ofZLatticeBasis_apply]
  rw [equal]
  exact b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr S.subtype_injective)

theorem primitiveFrame_span {L : Submodule ℤ E} [DiscreteTopology L] {r : ℕ}
    (P : PrimitivePlaneOfRank L r) : Submodule.span ℝ (Set.range (primitiveFrame P)) = P.1.1 := by
  let S := P.1.1
  let b := (primitiveBasis P).ofZLatticeBasis ℝ (latticeIn L S)
  have equal : primitiveFrame P = S.subtype ∘ b := by
    funext i
    change ((primitiveBasis P i : S) : E) = ((b i : S) : E)
    rw [Basis.ofZLatticeBasis_apply]
  rw [equal, Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
    Submodule.range_subtype]

/-- The chosen exterior representative separates different rank-r
primitive planes even though its sign depends on the basis. -/
theorem primitiveWedge_injective {L : Submodule ℤ E} [DiscreteTopology L] {r : ℕ} :
    Function.Injective (fun P : PrimitivePlaneOfRank L r => exteriorPower.ιMulti ℝ r (primitiveFrame P)) := by
  intro P Q equal
  have spans := span_eq_of_exterior_wedge_eq
    (primitiveFrame_independent P) (primitiveFrame_independent Q) equal
  rw [primitiveFrame_span P, primitiveFrame_span Q] at spans
  exact Subtype.ext (Subtype.ext spans)

/-- Bounded covolume gives a bounded ball in one fixed exterior lattice.
Its intersection with that lattice is finite, so the corresponding
primitive planes are finite as well. -/
theorem finite_primitive_planes_of_rank_covolume_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (r : ℕ) (D : ℝ) :
    {P : PrimitivePlaneOfRank L r | primitiveCovolume L P.1 ≤ D}.Finite := by
  let B := Module.finBasisOfFinrankEq ℤ L (ZLattice.rank ℝ L)
  let W := (B.ofZLatticeBasis ℝ L).exteriorPower r
  let : FiniteDimensional ℝ (⋀[ℝ]^r E) := W.finiteDimensional_of_finite
  let ballWedges : Set (⋀[ℝ]^r E) :=
    Metric.closedBall 0 D ∩ Submodule.span ℤ (Set.range W)
  have ballFinite : ballWedges.Finite :=
    ZSpan.setFinite_inter W Metric.isBounded_closedBall
  apply (ballFinite.preimage (primitiveWedge_injective (L := L) (r := r)).injOn).subset
  intro P hP
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    let : MeasurableSpace P.1.1 := borel P.1.1
    let : BorelSpace P.1.1 := ⟨rfl⟩
    have eqNorm := exterior_wedge_norm_eq_covolume P.1.1 (latticeIn L P.1.1) (primitiveBasis P)
    exact eqNorm.trans_le hP
  · exact exterior_wedge_mem_integer_span L B
      (fun i => ⟨primitiveFrame P i, (primitiveBasis P i).2⟩)

/-- Attainment of the minimum covolume among primitive planes in any
nonempty fixed rank. There is no artificial covolume ceiling in the
conclusion: an arbitrary witness provides the initial finite search. -/
theorem exists_min_covolume_primitive_rank (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (r : ℕ)
    (available : Nonempty (PrimitivePlaneOfRank L r)) :
    ∃ P : PrimitivePlaneOfRank L r,
      ∀ Q : PrimitivePlaneOfRank L r, primitiveCovolume L P.1 ≤ primitiveCovolume L Q.1 := by
  obtain ⟨first⟩ := available
  let D := primitiveCovolume L first.1
  let candidates : Set (PrimitivePlaneOfRank L r) := {P | primitiveCovolume L P.1 ≤ D}
  obtain ⟨P, inSet, least⟩ := Set.exists_min_image candidates (fun P => primitiveCovolume L P.1)
    (finite_primitive_planes_of_rank_covolume_le L r D) ⟨first, (show primitiveCovolume L first.1 ≤ D from le_rfl)⟩
  refine ⟨P, fun Q => ?_⟩
  by_cases within : primitiveCovolume L Q.1 ≤ D
  · exact least Q within
  · exact inSet.trans (le_of_not_ge within)

end KiwiLean.R189.StableMinima
