module

public import KiwiLean.Wave2_6Four

/-! The two lattice-empty subpolytopes of the four-dimensional witness.

The tables use the source's ten selected triples and one indicated sign vector
on each side, together with the five standard coordinate vectors. All exposing
objectives are projected integer objectives from the source affine chart.
-/

public section
namespace KiwiLean.Wave2_6

open Finset

private def plusTable4 : List (RawPoint4 × RawPoint4) :=
  [
    (⟨-1, 1, 1, 0⟩, ⟨-10000, 99, 100, 0⟩),
    (⟨-1, 1, 0, 1⟩, ⟨-10000, 99, 0, 100⟩),
    (⟨-1, 1, 0, 0⟩, ⟨-10100, -1, -100, -100⟩),
    (⟨-1, 0, 1, 1⟩, ⟨-9990, 10, 110, 110⟩),
    (⟨-1, 0, 1, 0⟩, ⟨-10100, -100, 0, -110⟩),
    (⟨-1, 0, 0, 1⟩, ⟨-10100, -100, -110, 0⟩),
    (⟨0, -1, 1, 1⟩, ⟨10, -9990, 109, 110⟩),
    (⟨0, -1, 1, 0⟩, ⟨-100, -10100, -1, -110⟩),
    (⟨0, -1, 0, 1⟩, ⟨-100, -10100, -110, 0⟩),
    (⟨0, 0, -1, 1⟩, ⟨-100, -100, -10100, -1⟩),
    (⟨-1, -1, 1, 1⟩, ⟨-1, -1, 0, 0⟩),
    (⟨1, 0, 0, 0⟩, ⟨80, 26, 8, 2⟩),
    (⟨0, 1, 0, 0⟩, ⟨26, 80, 8, 2⟩),
    (⟨0, 0, 1, 0⟩, ⟨26, 8, 80, 2⟩),
    (⟨0, 0, 0, 1⟩, ⟨26, 8, 2, 80⟩),
    (⟨0, 0, 0, 0⟩, ⟨-54, -72, -78, -80⟩)
  ]

private def minusTable4 : List (RawPoint4 × RawPoint4) :=
  [
    (⟨1, -1, 1, 0⟩, ⟨100, -10000, 99, 0⟩),
    (⟨1, 1, 0, -1⟩, ⟨110, 110, 10, -9990⟩),
    (⟨1, -1, 0, 0⟩, ⟨0, -10100, -100, -100⟩),
    (⟨1, 0, 1, -1⟩, ⟨100, 0, 100, -10000⟩),
    (⟨1, 0, -1, 0⟩, ⟨0, -110, -10100, -100⟩),
    (⟨1, 0, 0, -1⟩, ⟨1, -109, -99, -10099⟩),
    (⟨0, 1, -1, 1⟩, ⟨0, 100, -10000, 99⟩),
    (⟨0, 1, -1, 0⟩, ⟨-110, 0, -10100, -100⟩),
    (⟨0, 1, 0, -1⟩, ⟨-109, 1, -99, -10099⟩),
    (⟨0, 0, 1, -1⟩, ⟨-99, -99, 1, -10099⟩),
    (⟨1, 1, -1, -1⟩, ⟨0, 0, -1, -1⟩),
    (⟨1, 0, 0, 0⟩, ⟨80, 8, 2, 26⟩),
    (⟨0, 1, 0, 0⟩, ⟨2, 80, 26, 8⟩),
    (⟨0, 0, 1, 0⟩, ⟨2, 26, 80, 8⟩),
    (⟨0, 0, 0, 1⟩, ⟨26, 2, 8, 80⟩),
    (⟨0, 0, 0, 0⟩, ⟨-80, -78, -72, -54⟩)
  ]

private def exposureQ4 (s : Bool) : List (RawPoint4 × RawPoint4) :=
  if s then plusTable4 else minusTable4

private def rawQ4 (s : Bool) : Finset RawPoint4 := ((exposureQ4 s).map Prod.fst).toFinset

private def Q4 (s : Bool) : Finset Point4 := (rawQ4 s).map rawEmbedding4

/-- The selected generators of the positive-side subpolytope. -/
def Qplus4 : Finset Point4 := Q4 true

/-- The selected generators of the negative-side subpolytope. -/
def Qminus4 : Finset Point4 := Q4 false

private theorem card_Q4 (s : Bool) : (Q4 s).card = 16 := by
  rw [Q4, Finset.card_map]
  cases s <;> decide +kernel

theorem card_Qplus4 : Qplus4.card = 16 := card_Q4 true

theorem card_Qminus4 : Qminus4.card = 16 := card_Q4 false

private theorem rawQ4_subset (s : Bool) : rawQ4 s ⊆ rawV4 ∪ rawE4 := by
  cases s <;> decide +kernel

private theorem rawE4_subset_rawQ4 (s : Bool) : rawE4 ⊆ rawQ4 s := by
  cases s <;> decide +kernel

private theorem Q4_subset (s : Bool) : Q4 s ⊆ V4 ∪ E4 := by
  intro x hx
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
  rcases Finset.mem_union.mp (rawQ4_subset s hu) with hv | he
  · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u, hv, rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨u, he, rfl⟩)

theorem Qplus4_subset : Qplus4 ⊆ V4 ∪ E4 := Q4_subset true

theorem Qminus4_subset : Qminus4 ⊆ V4 ∪ E4 := Q4_subset false

private theorem E4_subset_Q4 (s : Bool) : E4 ⊆ Q4 s := by
  intro x hx
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
  exact Finset.mem_map.mpr ⟨u, rawE4_subset_rawQ4 s hu, rfl⟩

theorem E4_subset_Qplus4 : E4 ⊆ Qplus4 := E4_subset_Q4 true

theorem E4_subset_Qminus4 : E4 ⊆ Qminus4 := E4_subset_Q4 false

private theorem rawQ4_old_vertices_disjoint :
    Disjoint (rawQ4 true ∩ rawV4) (rawQ4 false ∩ rawV4) := by decide +kernel

/-- The two sides have no common vertex of the old hull. -/
theorem Qplus4_Qminus4_old_disjoint :
    Disjoint (Qplus4 ∩ V4) (Qminus4 ∩ V4) := by
  rw [Qplus4, Qminus4, Q4, Q4, V4, ← Finset.map_inter, ← Finset.map_inter, Finset.disjoint_map]
  exact rawQ4_old_vertices_disjoint

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem exposuresQ4_checked (s : Bool) :
    ∀ vw ∈ exposureQ4 s, ∀ x ∈ rawQ4 s, x ≠ vw.1 →
      rawDot4 vw.2 x < rawDot4 vw.2 vw.1 := by
  cases s <;> decide +kernel

private theorem Q4_exposes (s : Bool) :
    ∀ v ∈ Q4 s, ∃ w : Point4, ∀ u ∈ Q4 s, u ≠ v → dot4 w u < dot4 w v := by
  intro v hv
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
  obtain ⟨vw, htable, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  refine ⟨vw.2.toPoint, fun u hu hne => ?_⟩
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hu
  have hy' : y ≠ vw.1 := fun he => hne (congrArg rawEmbedding4 he)
  change dot4 vw.2.toPoint y.toPoint < dot4 vw.2.toPoint vw.1.toPoint
  rw [← rawDot4_eq, ← rawDot4_eq]
  exact exposuresQ4_checked s vw htable y hy hy'

theorem Qplus4_exposes :
    ∀ v ∈ Qplus4, ∃ w : Point4, ∀ u ∈ Qplus4, u ≠ v → dot4 w u < dot4 w v :=
  Q4_exposes true

theorem Qminus4_exposes :
    ∀ v ∈ Qminus4, ∃ w : Point4, ∀ u ∈ Qminus4, u ≠ v → dot4 w u < dot4 w v :=
  Q4_exposes false

private noncomputable def hullQ4 (s : Bool) : Set (Fin 4 → ℝ) :=
  convexHull ℝ (realPoint4 '' (Q4 s : Set Point4))

/-- The positive-side subpolytope of the four-dimensional hull. -/
@[expose] noncomputable def hullQplus4 : Set (Fin 4 → ℝ) :=
  convexHull ℝ (realPoint4 '' (Qplus4 : Set Point4))

/-- The negative-side subpolytope of the four-dimensional hull. -/
@[expose] noncomputable def hullQminus4 : Set (Fin 4 → ℝ) :=
  convexHull ℝ (realPoint4 '' (Qminus4 : Set Point4))

theorem hullQplus4_def :
    hullQplus4 = convexHull ℝ (realPoint4 '' (Qplus4 : Set Point4)) := rfl

theorem hullQminus4_def :
    hullQminus4 = convexHull ℝ (realPoint4 '' (Qminus4 : Set Point4)) := rfl

private theorem hullQ4_subset_hull4 (s : Bool) : hullQ4 s ⊆ hull4 := by
  apply convexHull_min _ hull4_convex
  rintro _ ⟨z, hz, rfl⟩
  exact (mem_hull4_iff z).mpr (Finset.mem_union.mp (Q4_subset s hz))

theorem hullQplus4_subset_hull4 : hullQplus4 ⊆ hull4 := hullQ4_subset_hull4 true

theorem hullQminus4_subset_hull4 : hullQminus4 ⊆ hull4 := hullQ4_subset_hull4 false

private theorem hullQ4_extremePoints (s : Bool) :
    (hullQ4 s).extremePoints ℝ = realPoint4 '' (Q4 s : Set Point4) :=
  extremePoints_of_integer_exposures (Q4 s) (Q4_exposes s)

theorem hullQplus4_extremePoints :
    hullQplus4.extremePoints ℝ = realPoint4 '' (Qplus4 : Set Point4) :=
  hullQ4_extremePoints true

theorem hullQminus4_extremePoints :
    hullQminus4.extremePoints ℝ = realPoint4 '' (Qminus4 : Set Point4) :=
  hullQ4_extremePoints false

theorem hullQplus4_vertex_count : (hullQplus4.extremePoints ℝ).ncard = 16 := by
  rw [hullQplus4_extremePoints, Set.ncard_image_of_injective _ realPoint4_injective,
    Set.ncard_coe_finset, card_Qplus4]

theorem hullQminus4_vertex_count : (hullQminus4.extremePoints ℝ).ncard = 16 := by
  rw [hullQminus4_extremePoints, Set.ncard_image_of_injective _ realPoint4_injective,
    Set.ncard_coe_finset, card_Qminus4]

private theorem mem_hullQ4_iff (s : Bool) (z : Point4) :
    realPoint4 z ∈ hullQ4 s ↔ z ∈ Q4 s := by
  constructor
  · intro hz
    have hs := hullQ4_subset_hull4 s
    rcases (mem_hull4_iff z).mp (hs hz) with hV | hE
    · have hP := (realPoint4_mem_extremePoints_iff z).mpr hV
      have hQ : realPoint4 z ∈ (hullQ4 s).extremePoints ℝ :=
        ⟨hz, fun _ ha _ hb hc => hP.2 (hs ha) (hs hb) hc⟩
      rw [hullQ4_extremePoints] at hQ
      obtain ⟨v, hv, he⟩ := hQ
      exact realPoint4_injective he ▸ hv
    · exact E4_subset_Q4 s hE
  · intro hz
    exact subset_convexHull ℝ _ (Set.mem_image_of_mem _ hz)

/-- Every integer point in the positive-side subpolytope is a listed generator. -/
theorem mem_hullQplus4_iff (z : Point4) :
    realPoint4 z ∈ hullQplus4 ↔ z ∈ Qplus4 := mem_hullQ4_iff true z

/-- Every integer point in the negative-side subpolytope is a listed generator. -/
theorem mem_hullQminus4_iff (z : Point4) :
    realPoint4 z ∈ hullQminus4 ↔ z ∈ Qminus4 := mem_hullQ4_iff false z

theorem hullQplus4_lattice_empty (z : Point4) (hz : realPoint4 z ∈ hullQplus4) :
    realPoint4 z ∈ hullQplus4.extremePoints ℝ := by
  rw [hullQplus4_extremePoints]
  exact Set.mem_image_of_mem _ ((mem_hullQplus4_iff z).mp hz)

theorem hullQminus4_lattice_empty (z : Point4) (hz : realPoint4 z ∈ hullQminus4) :
    realPoint4 z ∈ hullQminus4.extremePoints ℝ := by
  rw [hullQminus4_extremePoints]
  exact Set.mem_image_of_mem _ ((mem_hullQminus4_iff z).mp hz)

#print axioms hullQplus4_vertex_count
#print axioms hullQminus4_vertex_count
#print axioms Qplus4_Qminus4_old_disjoint
#print axioms Qplus4_exposes
#print axioms Qminus4_exposes
#print axioms hullQplus4_lattice_empty
#print axioms hullQminus4_lattice_empty

end KiwiLean.Wave2_6
