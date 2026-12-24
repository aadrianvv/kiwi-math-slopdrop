import KiwiLean.R404.Dec24GPSPolygonFrontier
import Mathlib.Topology.Algebra.Module.Cardinality

/-! A genuinely free choice in the occupation stencil is the grid spacing.
It can be taken from any open interval and can miss the boundary lines of
all predetermined nonzero window apertures, simultaneously for every grid
centre. No stochastic exceptional set or change to the chosen apertures. -/
noncomputable section
namespace KiwiLean.R404.UnmarkedArea
open Set Filter MeasureTheory ProbabilityTheory

theorem exists_spacing_avoiding_windows {I J : Type*} [Countable I] [Countable J]
    (unitCoord : I → ℝ) (window : J → ℝ) (wn : ∀ j, window j ≠ 0)
    {a b : ℝ} (ab : a < b) :
    ∃ h ∈ Ioo a b, ∀ i j, h*unitCoord i ≠ window j ∧ h*unitCoord i ≠ -window j := by
  let bad (t : I × J × Bool) :=
    (if t.2.2 then window t.2.1 else -(window t.2.1)) / unitCoord t.1
  obtain ⟨h,hh,hab⟩ := ((Set.countable_range bad).dense_compl ℝ).exists_between ab
  refine ⟨h,hab,?_⟩
  intro i j
  by_cases z : unitCoord i = 0
  · simp only [z,mul_zero,ne_eq,zero_eq_neg]
    exact ⟨(wn j).symm,wn j⟩
  · constructor
    · intro eq
      apply hh
      refine ⟨(i,j,true),?_⟩
      change window j / unitCoord i = h
      exact ((eq_div_iff z).mpr eq).symm
    · intro eq
      apply hh
      refine ⟨(i,j,false),?_⟩
      change -window j / unitCoord i = h
      exact ((eq_div_iff z).mpr eq).symm

/-- Entire doubly-infinite triangular deck at every cell number, for
arbitrarily many preassigned nonzero macro-window half widths. Physical
Cartesian normals may be oblique. -/
theorem exists_deck_spacing {K J : Type*} [Countable K] [Countable J]
    (normal : K → ℝ × ℝ) (window : J → ℝ) (wn : ∀ j, window j ≠ 0)
    {a b : ℝ} (ab : a < b) :
    ∃ h ∈ Ioo a b, ∀ (i j : ℤ) (k : K) (l : J),
      let c : ℝ × ℝ := ((i:ℝ)*(2*h)+h,(j:ℝ)*(2*h)+h)
      linearRead (normal k) c ≠ window l ∧ linearRead (normal k) c ≠ -window l := by
  let unit (t : ℤ × ℤ × K) := linearRead (normal t.2.2) (2*(t.1:ℝ)+1,2*(t.2.1:ℝ)+1)
  obtain ⟨h,hab,g⟩ := exists_spacing_avoiding_windows unit window wn ab
  refine ⟨h,hab,?_⟩
  intro i j k l
  have E : linearRead (normal k) ((i:ℝ)*(2*h)+h,(j:ℝ)*(2*h)+h) =
      h*unit (i,j,k) := by
    simp only [linearRead,unit]
    ring
  simpa only [E] using g (i,j,k) l

#print axioms exists_deck_spacing
end KiwiLean.R404.UnmarkedArea
end
