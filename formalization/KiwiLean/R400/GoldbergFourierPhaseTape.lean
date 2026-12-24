import KiwiLean.R400.GoldbergFourierSigns
import KiwiLean.R400.GoldbergFourierNumericTape

/-! A verified old phase tape can be reflected without recomputing the old exponentials. -/
set_option autoImplicit false
set_option Elab.async false

namespace KiwiLean.R400.FourierSigns

open NumericTape IntervalReplay FourierCheck

theorem negModePhaseTape (n : ℤ) {j : ℕ} {phases : List Rectangle}
    (tape : AcceptedTape (· + 1) (fun i => phaseBox n (signedSample i)) j phases) :
    AcceptedTape (· + 1) (fun i => phaseBox (-n) (signedSample i)) j (phases.map mirror) := by
  induction tape with
  | nil i => exact .nil i
  | cons head _ ih =>
    refine .cons ?_ ih
    rw [phaseBox_neg_mode, head]
    rfl

end KiwiLean.R400.FourierSigns

#print axioms KiwiLean.R400.FourierSigns.negModePhaseTape
