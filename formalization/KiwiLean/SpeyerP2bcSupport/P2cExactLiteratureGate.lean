module

public import KiwiLean.SpeyerP2bcSupport.P2cSpikePivot

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure KiwiLean.Speyer Matroid Set Polynomial
open scoped BigOperators Classical
variable {E : Type} [Fintype E]

/-- Rank-five, nominal-degree-five consequence of Maia–Lemos Theorem 1.2.
The nine-element exception cannot enter this statement. -/
def RankFiveLongCircuitOrTiplessSpike (E : Type) [Fintype E] : Prop :=
  ∀ M : Matroid E, CircuitConnected M → (∀ A B, ¬ProperTwoSeparation M A B) →
    M.eRank.toNat=5 → 5≤ nominalDegree M →
    (∃ C, M.IsCircuit C ∧ 5≤ C.ncard) ∨
      ∃ (f : Fin 10 ↪ E), range f=M.E ∧
        ∀ s : Finset (Fin 10), M.Indep (f '' (s : Set (Fin 10))) ↔ spikeIndep s

/-- Rank-six instance of Lemos–Oxley Theorem 1.5. -/
def RankSixLongCircuit (E : Type) [Fintype E] : Prop :=
  ∀ M : Matroid E, CircuitConnected M → (∀ A B, ¬ProperTwoSeparation M A B) →
    M.eRank.toNat=6 → 5≤ nominalDegree M →
    ∃ C, M.IsCircuit C ∧ 6≤ C.ncard

theorem lowRankCircumference_of_exact_gates (h₅ : RankFiveLongCircuitOrTiplessSpike E)
    (h₆ : RankSixLongCircuit E) : LowRankCircumference E := by
  intro M hm hn hl hu hd
  by_cases hr : M.eRank.toNat=5
  · rcases h₅ M hm hn hr hd with ⟨C,hC,hCr⟩ | ⟨f,hf,hrep⟩
    · exact Or.inl ⟨C,hC,hr.symm ▸ hCr⟩
    · exact Or.inr (rank_five_spike_pivot M hr f hf hrep)
  · have H : M.eRank.toNat=6 := by omega
    obtain ⟨C,hC,hCr⟩ := h₆ M hm hn H hd
    exact Or.inl ⟨C,hC,H.symm ▸ hCr⟩

#print axioms lowRankCircumference_of_exact_gates
end KiwiLean.Speyer.Structure.Cells
