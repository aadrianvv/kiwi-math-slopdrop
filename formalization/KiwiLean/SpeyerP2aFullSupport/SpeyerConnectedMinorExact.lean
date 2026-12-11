module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerRankCuts
public import KiwiLean.SpeyerP2aSupport.SpeyerP2aRelative

@[expose] public section

open Matroid
namespace KiwiLean.Speyer
open Structure

variable {E : Type*} [Finite E]

theorem rankConnected_iff_circuitConnected (M : Matroid E) :
    RankIsConnected M ↔ CircuitConnected M :=
  rankConnected_pair_circuit_iff M

theorem connected_minor_step_checked : ConnectedMinorStep E := by
  intro N M hNM hneq hN hM _
  obtain ⟨P,⟨e,he,hstep⟩,hp,hNP⟩ := rankConnected_minor_singleton_step hNM hneq
    ((rankConnected_iff_circuitConnected _).mpr hM)
    ((rankConnected_iff_circuitConnected _).mpr hN)
  refine ⟨e,he,?_⟩
  rcases hstep with rfl | rfl
  · exact Or.inl ⟨(rankConnected_iff_circuitConnected _).mp hp,hNP⟩
  · exact Or.inr ⟨(rankConnected_iff_circuitConnected _).mp hp,hNP⟩

#print axioms connected_minor_step_checked
end KiwiLean.Speyer
