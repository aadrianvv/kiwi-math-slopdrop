module

public import KiwiLean.Wave51_7Certificate
public import KiwiLean.Wave51_7Interval

/-! The exact four-colour interval Schur threshold. The quarter-grid
refutation checks its initial clauses and resolution steps in Lean. -/

public section
namespace KiwiLean.Wave51_7

theorem quarter_grid_obstruction :
    ¬ ∃ c : QuarterPoint → Fin 4, FiniteQuarterSchurFree c := by
  intro h
  obtain ⟨c, hc⟩ := quarter_colorability_iff.mpr h
  obtain ⟨v, basis⟩ := ruleBasis_of_quarter hc
  exact Resolution.empty_false (quarterTraceProof v basis)

/-- A closed interval forces a monochromatic sum exactly from endpoint 41 onwards. -/
theorem four_colour_interval_iff (T : ℝ) : IntervalSchurProperty 4 T ↔ 41 ≤ T :=
  interval_schur_property_four quarter_grid_obstruction T

theorem four_colour_interval_threshold : intervalSchurNumber 4 = 41 :=
  interval_schur_number_four quarter_grid_obstruction

theorem four_colour_strict_gap : intervalSchurNumber 4 < (integerSchurNumber 4 : ℝ) :=
  interval_schur_gap_four quarter_grid_obstruction

theorem interval_discrete_conjecture_false :
    ¬ ∀ r, 0 < r → intervalSchurNumber r = (integerSchurNumber r : ℝ) :=
  interval_schur_conjecture_fails quarter_grid_obstruction

#print axioms quarter_grid_obstruction
#print axioms four_colour_interval_iff
#print axioms four_colour_interval_threshold
#print axioms four_colour_strict_gap
#print axioms interval_discrete_conjecture_false

end KiwiLean.Wave51_7
