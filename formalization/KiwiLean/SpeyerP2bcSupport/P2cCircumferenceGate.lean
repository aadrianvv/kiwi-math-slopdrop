module

public import KiwiLean.SpeyerP2bcSupport.P2cThreeConnected
public import KiwiLean.SpeyerP2bcSupport.P2cLongCircuitPivot

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure KiwiLean.Speyer Matroid Set
open scoped BigOperators Classical ENat

variable {E : Type} [Fintype E]

theorem rank_corank_ground_card (M : Matroid E) :
    M.eRank.toNat+M✶.eRank.toNat=M.E.ncard := by
  have H := zRank_dual_add M (Subset.rfl : M.E⊆M.E)
  have L : zRank M✶ M.E = (M✶.eRank.toNat : ℤ) := by
    unfold zRank
    rw [←dual_ground (M:=M),eRk_ground]
  have R : zRank M M.E = (M.eRank.toNat : ℤ) := by unfold zRank; rw [eRk_ground]
  have Z : zRank M (∅ : Set E)=0 := by simp [zRank]
  rw [Set.sdiff_self,L,R,Z,zero_add] at H
  change M.eRank.toNat+M✶.eRank.toNat=M.E.encard.toNat
  change (M✶.eRank.toNat : ℤ)+(M.eRank.toNat : ℤ)=(M.E.encard.toNat : ℤ) at H
  omega

/-- Only the independent circumference theorem, including its exceptional
rank-five case. The connectedness of both minors is not an input. -/
def LowRankCircumference (E : Type) [Fintype E] : Prop :=
  ∀ M : Matroid E, CircuitConnected M → (∀ A B, ¬ProperTwoSeparation M A B) →
    5 ≤ M.eRank.toNat → M.eRank.toNat≤6 → 5≤ nominalDegree M →
    (∃ C, M.IsCircuit C ∧ M.eRank.toNat≤ C.ncard) ∨
    (∃ e∈M.E, ∃ C, (M ＼ {e}).IsCircuit C ∧ (M ／ {e}).Spanning C)

def LowRankStructure (E : Type) [Fintype E] : Prop :=
  ∀ M : Matroid E, CircuitConnected M → cleanGround M →
    5 ≤ M.eRank.toNat → M.eRank.toNat ≤ 6 → 5 ≤ nominalDegree M →
    (∃ (A B : Matroid E), A.E.Nonempty ∧ B.E.Nonempty ∧
      A.E.ncard < M.E.ncard ∧ B.E.ncard < M.E.ncard ∧
      A.eRank.toNat ≤ M.eRank.toNat ∧ B.eRank.toNat ≤ M.eRank.toNat ∧
      actualG A * actualG B = Polynomial.X * actualG M) ∨
    (∃ e∈M.E, CircuitConnected (M ＼ {e}) ∧ CircuitConnected (M ／ {e}) ∧
      ∃ C, (M ＼ {e}).IsCircuit C ∧ (M ／ {e}).Spanning C)

theorem lowRankStructure_of_circumference (hf : LowRankCircumference E) :
    LowRankStructure E := by
  intro M hm hc hl hu hd
  by_cases H : ∃ A B, ProperTwoSeparation M A B
  · obtain ⟨A,B,h⟩ := H
    exact Or.inl (actualG_proper_twoSep_induction M h hm hc)
  push Not at H
  have hs : 10≤ M.E.ncard := by
    have hr := rank_corank_ground_card M
    have hk : 5≤ M✶.eRank.toNat := hd.trans (min_le_right _ _)
    omega
  have hP : ∃ e∈M.E, ∃ C, (M ＼ {e}).IsCircuit C ∧ (M ／ {e}).Spanning C := by
    rcases hf M hm H hl hu hd with ⟨C,hC,hCr⟩|hE
    · have hCne : C≠M.E := by
        intro q
        have hR := congrArg ENat.toNat hC.eRk_add_one_eq
        rw [ENat.toNat_add (finite_eRk M C) (by simp : (1:ℕ∞) ≠ ⊤),q,eRk_ground,ENat.toNat_one] at hR
        change _=M.E.ncard at hR
        omega
      obtain ⟨e,he,hdel,hspan⟩ := long_circuit_selects_cubic_pivot M hC hCne hCr
      exact ⟨e,he,C,hdel,hspan⟩
    · exact hE
  obtain ⟨e,he,C,hC,hCs⟩ := hP
  obtain ⟨hD,hK⟩ := clean_three_connected_minors M hm (by omega) H he
  exact Or.inr ⟨e,he,hD,hK,C,hC,hCs⟩

#print axioms lowRankStructure_of_circumference
end KiwiLean.Speyer.Structure.Cells
