module

public import KiwiLean.SpeyerP2bFull
public import KiwiLean.SpeyerP2bcSupport.P2cConditionalComplete

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer KiwiLean.Speyer.Structure.Cells Matroid Polynomial

/-- All coefficients are nonnegative if the nominal degree is at most five,
and the cubic coefficient is nonnegative if it is at most six. -/
theorem speyer_small_nominal_degree_nonnegative {E : Type} [Fintype E] (M : Matroid E) :
    (nominalDegree M≤5 → ∀ k,0≤(actualG M).coeff k) ∧
    (nominalDegree M≤6 → 0≤(actualG M).coeff 3) :=
  actualG_p2c_of_penultimate M speyer_penultimate_nonnegative

#print axioms speyer_small_nominal_degree_nonnegative
end KiwiLean.Speyer.Structure.Penultimate
