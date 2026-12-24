import KiwiLean.P5d.DimensionMaxima
import KiwiLean.P5e.StandardEndpoint

/-! Simultaneous attainment in the standard plane, separately
available without any walk in the statement. -/
namespace KiwiLean.P5e
open MeasureTheory KiwiLean.P5d
open scoped ENNReal
noncomputable section

theorem standard_planar_dimension_maxima :
    ∀ᵐ f : WalkPath 2 ∂(wiener Pieces.unitCov : Measure (WalkPath 2)),
      ∃ T : Set (↥unitInterval), IsCompact T ∧ T.Nonempty ∧
      (∀ r : Fin 2, StrictMonoOn (fun t ↦ f t r) T) ∧ MonotoneOn f T ∧
      dimH T = ENNReal.ofReal (gamma (wiener Pieces.unitCov)) ∧
      upperMinkowski T = ENNReal.ofReal (gamma (wiener Pieces.unitCov)) ∧
      IsGreatest {v | ∃ E : Set (↥unitInterval),
        (∀ r : Fin 2, StrictMonoOn (fun t ↦ f t r) E) ∧ dimH E = v}
        (ENNReal.ofReal (gamma (wiener Pieces.unitCov))) ∧
      IsGreatest {v | ∃ E : Set (↥unitInterval), MonotoneOn f E ∧ dimH E = v}
        (ENNReal.ofReal (gamma (wiener Pieces.unitCov))) ∧
      IsGreatest {v | ∃ E : Set (↥unitInterval),
        (∀ r : Fin 2, StrictMonoOn (fun t ↦ f t r) E) ∧ upperMinkowski E = v}
        (ENNReal.ofReal (gamma (wiener Pieces.unitCov))) ∧
      IsGreatest {v | ∃ E : Set (↥unitInterval), MonotoneOn f E ∧ upperMinkowski E = v}
        (ENNReal.ofReal (gamma (wiener Pieces.unitCov))) :=
  dimension_maxima (by decide : 2 ≤ 2) Matrix.PosDef.one

#print axioms standard_planar_dimension_maxima
end
end KiwiLean.P5e