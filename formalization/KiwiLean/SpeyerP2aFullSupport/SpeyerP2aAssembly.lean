module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerActualSeriesParallel
public import KiwiLean.SpeyerP2aFullSupport.SpeyerComponentReduction

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Matroid Polynomial

variable {E : Type*} [Finite E]

theorem actual_p2a_assembly (h : FSSPositivePair E) :
    (∀ M : Matroid E, 0 ≤ (actualG M).coeff 2) ∧
    (∀ N M : Matroid E, N ≤m M → CircuitConnected N → CircuitConnected M →
      2 ≤ N.E.ncard → (actualG N).coeff 2 ≤ (actualG M).coeff 2) :=
  speyer_p2a_quadratic_from_published_interfaces actualG actualG_FSSDiagonal h
    actualG_series_parallel actualG_ComponentReduction connected_minor_step_checked

#print axioms actual_p2a_assembly
end KiwiLean.Speyer.Structure
