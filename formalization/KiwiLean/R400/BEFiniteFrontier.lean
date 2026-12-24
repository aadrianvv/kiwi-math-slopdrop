import KiwiLean.R400.BEPerimeterCoordinate
import KiwiLean.R400.BEJordanBoundary

namespace KiwiLean.R400.BEFiniteFrontier
open Complex Set Filter Topology Function
open BECompactQuadrilateral BEJordanBoundary BEPerimeterCoordinate ReflectedSlit
noncomputable section

def undo (w : ℂ) : ℂ := w⁻¹ - I

theorem undo_compactify (z : ℂ) : undo (compactify z) = z := by
  simp [undo, compactify]

theorem compactify_undo (w : ℂ) : compactify (undo w) = w := by
  simp [undo, compactify]

theorem continuousAt_undo {w : ℂ} (hw : w ≠ 0) : ContinuousAt undo w :=
  (continuousAt_inv₀ hw).sub continuousAt_const

def closedEpigraph : Set ℂ := {z | 0 ≤ z.re ∧ z.re ≤ 2 ∧ lowerHeight z.re ≤ z.im}

theorem isClosed_closedEpigraph : IsClosed closedEpigraph :=
  (isClosed_le continuous_const Complex.continuous_re).inter <|
    (isClosed_le Complex.continuous_re continuous_const).inter
      (isClosed_le (by unfold lowerHeight; fun_prop) Complex.continuous_im)

theorem undo_in_epigraph {w : ℂ} (hw : w ∈ closure compactDomain) (hn : w ≠ 0) :
    undo w ∈ closedEpigraph := by
  let : NeBot (𝓝[compactDomain] w) := mem_closure_iff_nhdsWithin_neBot.mp hw
  apply isClosed_closedEpigraph.mem_of_tendsto ((continuousAt_undo hn).continuousWithinAt (s := compactDomain))
  filter_upwards [eventually_mem_nhdsWithin (a := w) (s := compactDomain)] with v hv
  obtain ⟨z, hz, rfl⟩ := hv
  rw [undo_compactify]
  obtain ⟨h0, h2, hi⟩ := (mem_quadrilateral_iff_epigraph z).1 hz
  exact ⟨h0.le, h2.le, hi.le⟩

theorem boundary_iff_outside {z : ℂ} :
    z ∈ finiteBoundary ↔ z ∈ closedEpigraph ∧ z ∉ quadrilateral := by
  rw [mem_quadrilateral_iff_epigraph]
  change ((z.re = 0 ∧ lowerHeight z.re ≤ z.im) ∨
    (0 ≤ z.re ∧ z.re ≤ 2 ∧ z.im = lowerHeight z.re) ∨
    (z.re = 2 ∧ lowerHeight z.re ≤ z.im)) ↔
      (0 ≤ z.re ∧ z.re ≤ 2 ∧ lowerHeight z.re ≤ z.im) ∧
        ¬ (0 < z.re ∧ z.re < 2 ∧ lowerHeight z.re < z.im)
  constructor
  · rintro (⟨hl, hh⟩ | ⟨hl, hr, hh⟩ | ⟨hr, hh⟩)
    · rw [hl] at *
      exact ⟨⟨le_rfl, by norm_num, hh⟩, fun h => (lt_irrefl _ h.1).elim⟩
    · exact ⟨⟨hl, hr, hh.ge⟩, fun h => (ne_of_lt h.2.2 hh.symm).elim⟩
    · rw [hr] at *
      exact ⟨⟨by norm_num, le_rfl, hh⟩, fun h => (lt_irrefl _ h.2.1).elim⟩
  · rintro ⟨⟨hl, hr, hh⟩, hn⟩
    by_cases h0 : z.re = 0
    · exact Or.inl ⟨h0, hh⟩
    by_cases h2 : z.re = 2
    · exact Or.inr (Or.inr ⟨h2, hh⟩)
    right; left
    exact ⟨hl, hr, le_antisymm (le_of_not_gt fun h =>
      hn ⟨lt_of_le_of_ne hl (Ne.symm h0), lt_of_le_of_ne hr h2, h⟩) hh⟩

theorem undo_in_boundary {w : ℂ} (hw : w ∈ frontier compactDomain) (hn : w ≠ 0) :
    undo w ∈ finiteBoundary := by
  rw [frontier, compactDomain_isOpen.interior_eq] at hw
  apply boundary_iff_outside.mpr
  refine ⟨undo_in_epigraph hw.1 hn, fun h => hw.2 ?_⟩
  exact ⟨undo w, h, compactify_undo w⟩

end
end KiwiLean.R400.BEFiniteFrontier
