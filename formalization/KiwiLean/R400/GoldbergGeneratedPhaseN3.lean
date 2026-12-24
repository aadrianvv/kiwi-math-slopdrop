import KiwiLean.R400.GoldbergGeneratedPhaseP3
import KiwiLean.R400.GoldbergFourierPhaseTape

/- Kernel-replayed numeric witness. The source of the literal data is untrusted. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 12000

namespace KiwiLean.R400.Generated.PhaseN3

open IntervalReplay FourierCheck NumericTape FourierSigns

def phaseRows : List Rectangle := KiwiLean.R400.Generated.PhaseP3.phaseRows.map mirror

theorem checkedPhaseTape :
    AcceptedTape (· + 1) (fun j => phaseBox (-3) (signedSample j)) 0 phaseRows :=
  negModePhaseTape (3) KiwiLean.R400.Generated.PhaseP3.checkedPhaseTape

end KiwiLean.R400.Generated.PhaseN3
