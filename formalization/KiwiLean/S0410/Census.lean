module

public import KiwiLean.S0410.Midpoint
public import KiwiLean.S0410.Census.Certified

@[expose] public section

namespace KiwiLean.S0410

theorem mid_not_pure : ¬ PureO (n := 3) midH :=
  mid_not_pure_of_chunkCensus chunkCensus_certified

#print axioms mid_not_pure

end KiwiLean.S0410
