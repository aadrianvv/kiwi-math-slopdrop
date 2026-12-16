import KiwiLean.R400.GoldbergGeneratedPhaseP2
import KiwiLean.R400.GoldbergFourierPhaseTape

/- Kernel-replayed numeric witness. The source of the literal data is untrusted. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 12000

namespace KiwiLean.R400.Generated.PhaseN2

open IntervalReplay FourierCheck NumericTape FourierSigns

def phaseRows : List Rectangle := KiwiLean.R400.Generated.PhaseP2.phaseRows.map mirror

theorem checkedPhaseTape :
    AcceptedTape (· + 1) (fun j => phaseBox (-2) (signedSample j)) 0 phaseRows :=
  negModePhaseTape (2) KiwiLean.R400.Generated.PhaseP2.checkedPhaseTape

end KiwiLean.R400.Generated.PhaseN2
