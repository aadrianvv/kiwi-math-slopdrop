import KiwiLean.R398.Dec23CriticalColorReversal
import KiwiLean.R404.TriangularAnnularTrialsHarris
/-! Unconditional reflected Bernoulli laws for the concrete closed annular circuit. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set MeasureTheory ProbabilityTheory KiwiLean.R398
open scoped ENNReal Classical
def closedShortcutCircuit (c : Site) (t : ℕ) : Set Config :=
  {ω | ∃ C : AnnularCandidate c t, ∀ z ∈ C.boundary, ω z = false}


namespace Pivotal
theorem dual_dual (p : Icc (0:ℝ) 1) : unitInterval.symm (unitInterval.symm p) = p := by
  apply Subtype.ext
  change 1-(1-(p:ℝ)) = (p:ℝ)
  ring

theorem measurePreserving_flipColors (p : Icc (0:ℝ) 1) :
    MeasurePreserving flipColors (siteLaw p) (siteLaw (unitInterval.symm p)) := by
  refine ⟨measurable_flipColors,?_⟩
  change (Measure.infinitePi (fun _ : Site => bernoulliMeasure true false p)).map
    (fun ω x => !ω x) = _
  rw [Measure.infinitePi_map_pi _ (fun _ => Measurable.of_discrete)]
  change (Measure.infinitePi (fun _ : Site => (bernoulliMeasure true false p).map Bool.not)) =
    Measure.infinitePi (fun _ : Site => bernoulliMeasure true false (unitInterval.symm p))
  simp only [map_bernoulliMeasure,Bool.not_true,Bool.not_false]
  simp only [bernoulliMeasure_def,dual_dual,add_comm]

end Pivotal
namespace RectPivotal
open Pivotal
theorem closedCircuit_eq_pullback (c : Site) (t : ℕ) :
    closedShortcutCircuit c t = R398.flipColors ⁻¹' openSurroundingCircuit c t := by
  ext ω
  constructor
  · rintro ⟨C,hC⟩
    exact ⟨C,fun x hx => by
      change (!ω x)=true
      rw [hC x hx]
      rfl⟩
  · rintro ⟨C,hC⟩
    exact ⟨C,fun x hx => by
      have h : (!ω x)=true := hC hx
      simpa using h⟩

theorem measureReal_closedCircuit (p : Set.Icc (0:ℝ) 1) (c : Site) (t : ℕ) :
    (siteLaw p).real (closedShortcutCircuit c t) =
      (siteLaw (unitInterval.symm p)).real (openSurroundingCircuit c t) := by
  rw [closedCircuit_eq_pullback]
  exact (measurePreserving_flipColors p).measureReal_preimage
    (measurableSet_openSurroundingCircuit c t).nullMeasurableSet


#print axioms measureReal_closedCircuit
end RectPivotal
end KiwiLean.R404.Triangular
end
