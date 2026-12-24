import KiwiLean.R400.GoldbergGeneratedPhaseP9
import KiwiLean.R400.GoldbergFourierPhaseTape

/- Kernel-replayed numeric witness. The source of the literal data is untrusted. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 12000

namespace KiwiLean.R400.Generated.PhaseN9

open IntervalReplay FourierCheck NumericTape FourierSigns

def phaseRows : List Rectangle := KiwiLean.R400.Generated.PhaseP9.phaseRows.map mirror

theorem checkedPhaseTape :
    AcceptedTape (· + 1) (fun j => phaseBox (-9) (signedSample j)) 0 phaseRows :=
  negModePhaseTape (9) KiwiLean.R400.Generated.PhaseP9.checkedPhaseTape

end KiwiLean.R400.Generated.PhaseN9
