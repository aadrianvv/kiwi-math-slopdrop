import KiwiLean.R398.Dec23PlacedCircuitCore
import KiwiLean.R398.RSWAnnularGeometry
import KiwiLean.R398.CircuitStage
namespace KiwiLean.R398.Arm

open KiwiLean.R404.Triangular Set MeasureTheory
open scoped ENNReal Classical
noncomputable section

def centeredTrialSuccess (c : Site) (n : ℕ) : Set Config :=
  {ω | ∃ C : AnnularCandidate c n, C.IsOpen ω}

theorem AnnularSearchRSW.centered_lower {p : ℝ} (rs : AnnularSearchRSW p)
    (c : Site) {n : ℕ} (hn : 20 ≤ n) : p ≤ (siteLaw critical).real (centeredTrialSuccess c n) := by
  have h := (rs.lower n hn).trans
    ((measurePreserving_shiftConfig critical c).measureReal_preimage
      ((trialSuccess_local n).measurableSet (finite_boxAround 0 n)).nullMeasurableSet).symm.le
  exact h.trans (measureReal_mono (by
    rintro ω ⟨C,hC⟩
    let P (z : Site) : Prop := ∃ C : AnnularCandidate z n, C.IsOpen ω
    exact (congrArg P (add_zero c)).mp ⟨C.shift c,C.shift_isOpen c hC⟩))

#print axioms AnnularSearchRSW.centered_lower
end
end KiwiLean.R398.Arm
