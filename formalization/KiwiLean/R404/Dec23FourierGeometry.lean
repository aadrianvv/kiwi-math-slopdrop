import KiwiLean.R404.Dec23PhysicalDyadicShells
import KiwiLean.R404.Dec23ActualTerminalShell
import KiwiLean.R404.Dec23BoundedRadius
import KiwiLean.R404.TriangularActualShellEq9
import KiwiLean.R404.TriangularWindowDyadic
import KiwiLean.R404.TriangularOutsideDyadic
/-! Close the actual window and reference Fourier estimates simultaneously from
ordinary finite-scale tests; no shell differences, Fourier observations,
limiting densities, or terminal volume positivity are hypotheses. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Classical Real
namespace KiwiLean.R404.Triangular
open RectangleCrossing

theorem exact_reference_fourier_of_geometry (face:SimpleOuterFaceBoundary) (sides:∀s:ℕ,0<s→CrosscutTwoSides s)
    (geo:∀s:ℝ,s=1∨s= -1→FisherGeometry (nearCriticalProbability s)) : ReferenceFourierInputs :=
  fun s ss j D D0=>dyadic_lattice_laws_of_fisher face sides _ (geo s ss) j D D0

theorem exact_window_shells_of_geometry (face:SimpleOuterFaceBoundary) (sides:∀s:ℕ,0<s→CrosscutTwoSides s)
    {lam:ℝ} (P:NearCriticalSpatialPath lam) (geo:FisherGeometry P.p) : HasWindowShellEstimates P := by
  intro j
  let D:ℝ:=(j:ℝ)+3
  have good:0≤D:=by unfold D; positivity
  obtain ⟨C,U,hC,hU,rest⟩:=dyadic_lattice_laws_of_fisher face sides P.p geo j D good
  refine ⟨D,C,U,good,hC,hU,?_,rest⟩
  dsimp only [D,volumeExponent,armExponent]
  ring_nf
  norm_num

#print axioms dyadic_lattice_laws_of_fisher
#print axioms exact_reference_fourier_of_geometry
#print axioms exact_window_shells_of_geometry
end KiwiLean.R404.Triangular
