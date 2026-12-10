module

public import KiwiLean.Wave2_6Extreme
public import KiwiLean.Wave2_6LiftExtreme
public import KiwiLean.Wave2_6LiftHull
public import KiwiLean.Wave2_6Parity
public import KiwiLean.Wave2_6Split

/-!
# Attainable lattice-polytope vertex counts in standard coordinates

A certificate gives the entire lattice point set and the exact real extreme
points of the convex hull. These are the finite vertex counts whose greatest
value is the polytopal quantity in Wave 2.6.
-/

@[expose] public section

namespace KiwiLean.Wave2_6

/-- A lattice polytope presented by its actual vertices and its nonvertex
lattice points, in standard integer coordinates. -/
structure LatticeHullCertificate {d : ℕ} (V X : Finset (Fin d → ℤ)) : Prop where
  nonempty : V.Nonempty
  disjoint : Disjoint V X
  extreme_eq :
    (convexHull ℝ (standardLattice '' (V : Set (Fin d → ℤ)))).extremePoints ℝ =
      standardLattice '' (V : Set (Fin d → ℤ))
  lattice_mem :
    ∀ z, standardLattice z ∈ convexHull ℝ (standardLattice '' (V : Set (Fin d → ℤ))) ↔
      z ∈ V ∨ z ∈ X

/-- The vertex counts of lattice polytopes with exactly `k` nonvertex
lattice points. -/
def attainableVertexCounts (d k : ℕ) : Set ℕ :=
  {m | ∃ V X : Finset (Fin d → ℤ), LatticeHullCertificate V X ∧ V.card = m ∧ X.card = k}

/-- The real-polytope certificate supplies the discrete closure property
used in the parity upper bounds. -/
theorem LatticeHullCertificate.midpointClosed {d : ℕ} {V X : Finset (Fin d → ℤ)}
    (h : LatticeHullCertificate V X) : MidpointClosed V X :=
  midpointClosed_of_convex V X (convex_convexHull ℝ _) h.extreme_eq h.lattice_mem

/-- Combine an attained value with a general midpoint upper bound. -/
theorem isGreatest_attainableVertexCounts_of_midpoint_bound {d k m : ℕ}
    (hm : m ∈ attainableVertexCounts d k)
    (hbound : ∀ V X : Finset (Fin d → ℤ), X.card = k → MidpointClosed V X →
      Disjoint V X → V.card ≤ m) :
    IsGreatest (attainableVertexCounts d k) m := by
  refine ⟨hm, ?_⟩
  rintro n ⟨V, X, h, rfl, hX⟩
  exact hbound V X hX h.midpointClosed h.disjoint

/-- The explicit three-dimensional hull has 18 actual vertices and five
nonvertex lattice points. -/
theorem eighteen_mem_attainable_three : 18 ∈ attainableVertexCounts 3 5 := by
  refine ⟨vertices3, nonvertices3, ?_, vertices3_card, nonvertices3_card⟩
  exact ⟨⟨vertex3 0, vertex3_mem_vertices3 0⟩, vertices3_nonvertices3_disjoint,
    hull3_extremePoints, lattice_mem_hull3_iff⟩

private theorem lift_mem_attainable (r : ℕ) :
    2^(r+5)+5 ∈ attainableVertexCounts (4+r) 5 := by
  let e := splitCoordinates 4 r ℤ
  let L := splitReal 4 r
  let W := liftGenerators r Qplus4 Qminus4
  let Y := liftExtras r
  let V := W.map e.symm.toEmbedding
  let X := Y.map e.symm.toEmbedding
  let P := convexHull ℝ (standardLattice '' (V : Set (Fin (4+r) → ℤ)))
  have hcast (z : Fin (4+r) → ℤ) : L (standardLattice z) = liftEmbed (e z) := rfl
  have hmap (U : Finset (ZLift r)) (z : Fin (4+r) → ℤ) :
      z ∈ U.map e.symm.toEmbedding ↔ e z ∈ U := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨w, hw, he⟩
      have hwz : w = e z := by
        simpa only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply] using congrArg e he
      exact hwz ▸ hw
    · intro hz
      exact ⟨e z, hz, e.symm_apply_apply z⟩
  have himage (U : Finset (ZLift r)) :
      L '' (standardLattice '' (U.map e.symm.toEmbedding : Set (Fin (4+r) → ℤ))) =
        liftEmbed '' (U : Set (ZLift r)) := by
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨e z, (hmap U z).mp hz, (hcast z).symm⟩
    · rintro ⟨p, hp, rfl⟩
      let z := e.symm p
      have hz : e z = p := e.apply_symm_apply p
      refine ⟨standardLattice z, ⟨z, (hmap U z).mpr (hz.symm ▸ hp), rfl⟩, ?_⟩
      rw [hcast, hz]
  have hP : L '' P = liftHull r Qplus4 Qminus4 := by
    have h := L.toLinearMap.image_convexHull (standardLattice '' (V : Set (Fin (4+r) → ℤ)))
    change L '' P = convexHull ℝ (L '' (standardLattice '' (V : Set (Fin (4+r) → ℤ)))) at h
    rw [h, himage W]
    rfl
  have hext : P.extremePoints ℝ = standardLattice '' (V : Set (Fin (4+r) → ℤ)) := by
    apply Set.image_injective.mpr L.injective
    rw [image_extremePoints L P, hP, liftHull_Qplus4_Qminus4_extremePoints, himage W]
  have hlat (z : Fin (4+r) → ℤ) : standardLattice z ∈ P ↔ z ∈ V ∨ z ∈ X := by
    have he : standardLattice z ∈ P ↔ L (standardLattice z) ∈ liftHull r Qplus4 Qminus4 := by
      rw [← hP]
      exact L.injective.mem_set_image.symm
    rw [he, hcast, liftHull4_lattice_mem_iff, hmap W, hmap Y]
  have hV : V.card = 2^(r+5)+5 := by
    change (W.map e.symm.toEmbedding).card = _
    rw [Finset.card_map, card_liftGenerators r card_Qplus4 card_Qminus4]
  have hX : X.card = 5 := by
    change (Y.map e.symm.toEmbedding).card = _
    rw [Finset.card_map, card_liftExtras]
  refine ⟨V, X, ⟨?_, ?_, hext, hlat⟩, hV, hX⟩
  · apply Finset.card_pos.mp
    rw [hV]
    exact Nat.zero_lt_succ _
  · exact (Finset.disjoint_map _).mpr (disjoint_liftGenerators_liftExtras r Qplus4 Qminus4)

/-- The concrete opposite-orthant witness, carried to the ordinary
integer lattice in every dimension at least four. -/
theorem pow_add_five_mem_attainable_of_four_le {d : ℕ} (hd : 4 ≤ d) :
    2^(d+1)+5 ∈ attainableVertexCounts d 5 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [show 4+r+1 = r+5 by omega]
  exact lift_mem_attainable r

#print axioms isGreatest_attainableVertexCounts_of_midpoint_bound
#print axioms eighteen_mem_attainable_three
#print axioms pow_add_five_mem_attainable_of_four_le

end KiwiLean.Wave2_6
