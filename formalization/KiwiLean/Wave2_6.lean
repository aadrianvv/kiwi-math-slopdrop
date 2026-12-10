module
public import KiwiLean.Wave2_6Extreme
public import KiwiLean.Wave2_6Four
public import KiwiLean.Wave2_6Helly

/-! Lower bounds for the five-point quantitative Helly numbers in three and
four dimensions, obtained from explicit convex families. -/
public section
namespace KiwiLean.Wave2_6

theorem nonvertex_set_hull3 :
    {z | realPoint3 z ∈ hull3 ∧ realPoint3 z ∉ hull3.extremePoints ℝ} =
      (nonvertices3 : Set ZPoint3) :=
  nonvertex_lattice_set realPoint3_injective vertices3 nonvertices3
    vertices3_nonvertices3_disjoint hull3_extremePoints lattice_mem_hull3_iff

/-- Exact counts for the specified three-dimensional real convex hull. -/
theorem three_dimensional_certificate :
    (hull3.extremePoints ℝ).ncard = 18 ∧
    {z | realPoint3 z ∈ hull3 ∧ realPoint3 z ∉ hull3.extremePoints ℝ}.ncard = 5 := by
  refine ⟨card_extremePoints_hull3, ?_⟩
  rw [nonvertex_set_hull3, Set.ncard_coe_finset, nonvertices3_card]

/-- Every quantitative Helly bound for five points of the three-dimensional
integer lattice is at least eighteen. -/
theorem helly_three_lower {t : ℕ} (ht : IsHellyBound realPoint3 5 t) : 18 ≤ t := by
  rw [← vertices3_card]
  apply card_le_hellyBound realPoint3_injective (P := hull3) (convex_convexHull ℝ _)
    vertices3 nonvertices3 (Finset.card_pos.mp (by rw [vertices3_card]; decide))
    vertices3_nonvertices3_disjoint
  · intro v hv
    rw [hull3_extremePoints]
    exact ⟨v, hv, rfl⟩
  · exact lattice_mem_hull3_iff
  · simpa only [nonvertices3_card] using ht

/-- Every quantitative Helly bound for five points of the four-dimensional
integer lattice is at least thirty-seven. -/
theorem helly_four_lower {t : ℕ} (ht : IsHellyBound realPoint4 5 t) : 37 ≤ t := by
  rw [← card_V4]
  apply card_le_hellyBound realPoint4_injective (P := hull4) (convex_convexHull ℝ _)
    V4 E4 (Finset.card_pos.mp (by rw [card_V4]; decide)) disjoint_V4_E4
  · intro v hv
    rw [hull4_extremePoints]
    exact ⟨v,hv,rfl⟩
  · exact mem_hull4_iff
  · simpa only [card_E4] using ht

#print axioms three_dimensional_certificate
#print axioms helly_three_lower
#print axioms helly_four_lower
end KiwiLean.Wave2_6
