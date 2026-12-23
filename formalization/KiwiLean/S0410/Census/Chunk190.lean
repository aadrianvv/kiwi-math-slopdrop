module

public import KiwiLean.S0410.CensusChunks

@[expose] public section

namespace KiwiLean.S0410

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem census_chunk_190 : censusCRange 22 27 34 = true := by
  decide +kernel

end KiwiLean.S0410
