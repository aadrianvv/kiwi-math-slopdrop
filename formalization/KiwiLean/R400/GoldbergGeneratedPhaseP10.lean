import KiwiLean.R400.GoldbergGeneratedPhaseN10
import KiwiLean.R400.GoldbergFourierPhaseTape

/- Kernel-replayed numeric witness. The source of the literal data is untrusted. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 12000

namespace KiwiLean.R400.Generated.PhaseP10

open IntervalReplay FourierCheck NumericTape FourierSigns

def phaseRows : List Rectangle := KiwiLean.R400.Generated.PhaseN10.phaseRows.map mirror

theorem checkedPhaseTape :
    AcceptedTape (· + 1) (fun j => phaseBox (10) (signedSample j)) 0 phaseRows := by
  have index : -(-10 : ℤ) = 10 := by decide +kernel
  simpa only [index, phaseRows] using (negModePhaseTape (-10) KiwiLean.R400.Generated.PhaseN10.checkedPhaseTape)

end KiwiLean.R400.Generated.PhaseP10
