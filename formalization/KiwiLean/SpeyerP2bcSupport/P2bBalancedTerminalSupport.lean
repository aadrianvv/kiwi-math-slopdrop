module

public import KiwiLean.SpeyerP2bcSupport.P2bTerminalContraction

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

theorem terminal_component_top_nonzero (M : Matroid E) (hc : cleanGround M)
    (hp : rankTop M≠0) (j : TerminalIdx M) : rankTop (M ↾ terminalBlock M j)≠0 := by
  let : Fintype (TerminalIdx M) := Fintype.ofFinite _
  have K := rankTop_terminalPart_product M hc (Finset.univ : Finset (TerminalIdx M))
  rw [terminalPart_univ,restrict_ground_eq_self] at K
  rw [K] at hp
  exact fun h=>hp (Finset.prod_eq_zero (Finset.mem_univ j) h)

theorem terminal_positive_complement_balanced (M : Matroid E) (hc : cleanGround M) (hp : rankTop M≠0) :
    let B := M.E\terminalPart M (positiveTerminal M)
    zCard B=2*zRank M B ∧ rankTop (M ↾ B)≠0 := by
  intro B
  let : Fintype (TerminalIdx M) := Fintype.ofFinite _
  let s := Finset.univ\positiveTerminal M
  have K : terminalPart M s=B := terminalPart_partition M _
  have dims := terminal_parts_rank_card_sum M s
  rw [K] at dims
  have each (j : TerminalIdx M) (hj : j∈s) :
      zCard (terminalBlock M j)=2*zRank M (terminalBlock M j) := by
    have H := terminal_component_top_nonzero M hc hp j
    have A := (rankTop_crowd_bound (M ↾ terminalBlock M j) H ∅ (empty_subset _)).1
    have hg : (M ↾ terminalBlock M j).E=terminalBlock M j := restrict_ground_eq
    have eq : zRank (M ↾ terminalBlock M j) (terminalBlock M j)=zRank M (terminalBlock M j) := by
      simp only [zRank,M.restrict_eRk_eq Subset.rfl]
    rw [hg,eq] at A
    have E₀ : zRank (M ↾ terminalBlock M j) ∅=0 := by simp [zRank]
    rw [E₀,ncard_empty,Int.natCast_zero] at A
    rw [←zCard_ncard] at A
    have J := (Finset.mem_sdiff.mp hj).2
    rw [positiveTerminal_mem] at J
    omega
  constructor
  · rw [dims.1,dims.2,Finset.mul_sum]
    exact Finset.sum_congr rfl each
  · rw [←K,rankTop_terminalPart_product M hc]
    exact Finset.prod_ne_zero_iff.mpr (fun j _=>terminal_component_top_nonzero M hc hp j)

theorem terminal_balance_rank_ineq (M : Matroid E) (hc : cleanGround M) (hp : rankTop M≠0) :
    let D := M.E\terminalPart M (positiveTerminal M)
    let L := M ↾ D
    (∀ X⊆D,zCard X≤2*zRank L X) ∧
    (∀ X⊆D,zCard X=2*zRank L X →
      zRank L X+zRank L (D\X)=zRank L D) := by
  intro D L
  have H := terminal_positive_complement_balanced M hc hp
  change zCard D=2*zRank M D ∧ rankTop L≠0 at H
  have g : L.E=D := restrict_ground_eq
  have eq : zRank L D=zRank M D := by
    change zRank (M ↾ D) D=_
    simp only [zRank,M.restrict_eRk_eq Subset.rfl]
  have z : (D.ncard:ℤ)-2*zRank L D=0 := by rw [eq,←zCard_ncard,H.1]; ring
  have B (X : Set E) (hX : X⊆D) := rankTop_crowd_bound L H.2 X (g.symm ▸ hX)
  constructor
  · intro X hX
    have K := (B X hX).1
    rw [g,z,←zCard_ncard] at K
    omega
  · intro X hX e
    have HH := (B X hX).2
    rw [g,z,←zCard_ncard,e,sub_self] at HH
    exact HH rfl

#print axioms terminal_balance_rank_ineq
end KiwiLean.Speyer.Structure.Cells
