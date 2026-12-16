import KiwiLean.R400.GoldbergGeneratedPhaseP1
import KiwiLean.R400.GoldbergFourierPhaseTape

/- Kernel-replayed numeric witness. The source of the literal data is untrusted. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 12000

namespace KiwiLean.R400.Generated.PhaseN1

open IntervalReplay FourierCheck NumericTape FourierSigns

def phaseRows : List Rectangle := KiwiLean.R400.Generated.PhaseP1.phaseRows.map mirror

theorem checkedPhaseTape :
    AcceptedTape (· + 1) (fun j => phaseBox (-1) (signedSample j)) 0 phaseRows :=
  negModePhaseTape (1) KiwiLean.R400.Generated.PhaseP1.checkedPhaseTape

end KiwiLean.R400.Generated.PhaseN1
