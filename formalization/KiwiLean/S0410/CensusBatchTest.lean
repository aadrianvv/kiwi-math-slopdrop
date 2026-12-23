module

public import KiwiLean.S0410.CensusDef

@[expose] public section

namespace KiwiLean.S0410

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem census_batch_test : censusC 0 1 = true := by
  decide +kernel

#print axioms census_batch_test

end KiwiLean.S0410
