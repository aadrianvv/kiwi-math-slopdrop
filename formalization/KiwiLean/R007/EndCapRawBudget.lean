import KiwiLean.R007.RawPacketBudget
/-! Genuine positive replacement mass: for both entire compact end
packets it is enough to bound two scalars, with a universal mass even
as the two intervals change their distance. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
theorem two_export_mass {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (u v:Driving) (h:⟪u,u⟫≤1/2) (g:⟪v,v⟫≤1/2) :
    3/4≤P.real {w| |J u w|<2 ∧ |J v w|<2} := by
  let A:={w|2≤|J u w|};let B:={w|2≤|J v w|}
  have m (x:Driving):MeasurableSet {w|2≤|J x w|}:=measurableSet_le measurable_const (continuous_abs.measurable.comp (eval_meas J x))
  have E:{w| |J u w|<2 ∧ |J v w|<2}=(A∪B)ᶜ:=by
    ext w;change (|J u w|<2 ∧ |J v w|<2) ↔ ¬(2≤|J u w| ∨ 2≤|J v w|);simp only [not_or,not_le]
  rw [E,measureReal_compl ((m u).union (m v)),probReal_univ]
  have F:=(measureReal_union_le (μ:=P) A B).trans (add_le_add (bounded_energy_tail law u h) (bounded_energy_tail law v g))
  linarith
#print axioms two_export_mass
end KiwiLean.R007.Gaussian
