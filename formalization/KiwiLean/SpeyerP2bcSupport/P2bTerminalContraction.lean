module

public import KiwiLean.SpeyerP2bcSupport.P2bPositiveTerminalSplit

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

omit [Fintype E] in
theorem flat_of_contract_nonloops (M : Matroid E) {X : Set E} (hX : X⊆M.E)
    (hn : ∀ i∈(M ／ X).E,(M ／ X).IsNonloop i) : M.IsFlat X := by
  apply isFlat_iff_closure_eq.mpr
  refine Subset.antisymm ?_ (M.subset_closure _)
  intro x hx
  by_contra hnX
  have H : x∈(M ／ X).E := ⟨M.closure_subset_ground X hx,hnX⟩
  have hl : (M ／ X).IsLoop x := (contract_isLoop_iff_mem_closure).mpr ⟨hx,hnX⟩
  exact (hn x H).not_isLoop hl

omit [Fintype E] in
theorem contract_nonloops_of_flat (M : Matroid E) {X : Set E} (hX : M.IsFlat X) :
    ∀ i∈(M ／ X).E,(M ／ X).IsNonloop i := by
  intro i hi
  rw [←not_isLoop_iff hi,contract_isLoop_iff_mem_closure,hX.closure]
  tauto

theorem terminalPart_contract_eq_restrict (M : Matroid E) (s : Finset (TerminalIdx M)) :
    M ／ terminalPart M s = M ↾ (M.E\terminalPart M s) := by
  let A := terminalPart M s
  let B := M.E\A
  have ag : A⊆M.E := terminalPart_ground M s
  have E' : A∪B=M.E := by rw [union_comm,sdiff_union_of_subset ag]
  have add := terminalPart_rank_add M s
  apply matroid_eq_of_zRanks (by rw [contract_ground,restrict_ground_eq])
  intro X hx
  have hX : X⊆B := hx
  have R := zRank_contract_add M ag hX
  have S := rank_split_additive (by simp [zRank]) (zRank_submod M)
    (disjoint_sdiff_right : Disjoint A B) (E'.symm ▸ add) (X:=A) (Y:=X) Subset.rfl hX
  have Q : zRank (M ↾ B) X=zRank M X := by simp [zRank,M.restrict_eRk_eq hX]
  have R' : zRank (M ／ A) X+zRank M A=zRank M (X∪A) := R
  change zRank (M ／ A) X=zRank (M ↾ B) X
  rw [Q]
  rw [union_comm A X] at S
  omega

theorem fullLoss_of_terminal_complement (M : Matroid E) {F : Set E} (hf : F⊆M.E)
    (s : Finset (TerminalIdx (M ／ F))) :
    let Q := M ／ F
    let B := terminalPart Q s
    let H := M.E\B
    FullLoss M B H F ∧ (M ／ H)=Q ↾ B ∧ ((M ↾ H) ／ F)=Q ↾ (Q.E\B) := by
  intro Q B H
  have bQ : B⊆Q.E := terminalPart_ground Q _
  have g : Q.E=M.E\F := contract_ground _ _
  have bh : B⊆M.E := bQ.trans (g ▸ sdiff_subset)
  have fH : F⊆H := fun i hi=>⟨hf hi,fun h=>(bQ h).2 hi⟩
  have p : Q.E\B=H\F := by
    change (M.E\F)\B=(M.E\B)\F
    ext x; simp only [mem_sdiff]; tauto
  have fg : F∪(Q.E\B)=H := by rw [p,union_comm,sdiff_union_of_subset fH]
  have eq : Q ／ (Q.E\B)=M ／ H := by
    change M ／ F ／ (Q.E\B) = _
    rw [contract_contract,fg]
  let : Fintype (TerminalIdx Q) := Fintype.ofFinite _
  have comp : terminalPart Q (Finset.univ\s)=Q.E\B :=
    terminalPart_partition Q _
  have qa : (M ／ H)=Q ↾ B := by
    rw [←eq,←comp,terminalPart_contract_eq_restrict,comp]
    have K : Q.E\(Q.E\B)=B := by rw [Set.sdiff_sdiff_right_self,inter_eq_right.mpr bQ]
    rw [K]
  have gU : H∪B=M.E := sdiff_union_of_subset bh
  have qA := terminalPart_rank_add Q s
  have qr := zRank_contract_add M hf (show B⊆M.E\F from bQ)
  have lh := zRank_contract_add M (sdiff_subset : H⊆M.E) (show B⊆M.E\H from by
    intro x hx; exact ⟨bh hx,fun hg=>hg.2 hx⟩)
  have qh := zRank_contract_add M hf (show H\F⊆M.E\F from sdiff_subset_sdiff_left sdiff_subset)
  rw [union_comm B F] at qr
  rw [union_comm B H,gU] at lh
  rw [sdiff_union_of_subset fH,←p] at qh
  have U : zRank (M ／ H) B=zRank Q B := by
    rw [qa]
    simp [zRank,Q.restrict_eRk_eq Subset.rfl]
  rw [U] at lh
  change zRank Q (Q.E\B)+zRank M F=zRank M H at qh
  change zRank Q B+zRank Q (Q.E\B)=zRank Q Q.E at qA
  change zRank Q B+zRank M F=zRank M (F∪B) at qr
  change zRank Q B+zRank M H=zRank M M.E at lh
  refine ⟨⟨fH,?_⟩,qa,?_⟩
  · unfold rankLoss; rw [gU]
    omega
  · rw [p]
    exact restrict_contract_eq_contract_restrict M fH

theorem fullLoss_of_terminal_positive_complement (M : Matroid E) {F : Set E} (hf : F⊆M.E) :
    let Q := M ／ F
    let B := terminalPart Q (positiveTerminal Q)
    let H := M.E\B
    FullLoss M B H F ∧ (M ／ H)=Q ↾ B ∧ ((M ↾ H) ／ F)=Q ↾ (Q.E\B) := by
  intro Q B H
  have bQ : B⊆Q.E := terminalPart_ground Q _
  have g : Q.E=M.E\F := contract_ground _ _
  have bh : B⊆M.E := bQ.trans (g ▸ sdiff_subset)
  have fH : F⊆H := fun i hi=>⟨hf hi,fun h=>(bQ h).2 hi⟩
  have p : Q.E\B=H\F := by
    change (M.E\F)\B=(M.E\B)\F
    ext x; simp only [mem_sdiff]; tauto
  have fg : F∪(Q.E\B)=H := by rw [p,union_comm,sdiff_union_of_subset fH]
  have eq : Q ／ (Q.E\B)=M ／ H := by
    change M ／ F ／ (Q.E\B) = _
    rw [contract_contract,fg]
  let : Fintype (TerminalIdx Q) := Fintype.ofFinite _
  have comp : terminalPart Q (Finset.univ\positiveTerminal Q)=Q.E\B :=
    terminalPart_partition Q _
  have qa : (M ／ H)=Q ↾ B := by
    rw [←eq,←comp,terminalPart_contract_eq_restrict,comp]
    have K : Q.E\(Q.E\B)=B := by rw [Set.sdiff_sdiff_right_self,inter_eq_right.mpr bQ]
    rw [K]
  have gU : H∪B=M.E := sdiff_union_of_subset bh
  have qA := terminalPart_rank_add Q (positiveTerminal Q)
  have qr := zRank_contract_add M hf (show B⊆M.E\F from bQ)
  have lh := zRank_contract_add M (sdiff_subset : H⊆M.E) (show B⊆M.E\H from by
    intro x hx; exact ⟨bh hx,fun hg=>hg.2 hx⟩)
  have qh := zRank_contract_add M hf (show H\F⊆M.E\F from sdiff_subset_sdiff_left sdiff_subset)
  rw [union_comm B F] at qr
  rw [union_comm B H,gU] at lh
  rw [sdiff_union_of_subset fH,←p] at qh
  have U : zRank (M ／ H) B=zRank Q B := by
    rw [qa]
    simp [zRank,Q.restrict_eRk_eq Subset.rfl]
  rw [U] at lh
  change zRank Q (Q.E\B)+zRank M F=zRank M H at qh
  change zRank Q B+zRank Q (Q.E\B)=zRank Q Q.E at qA
  change zRank Q B+zRank M F=zRank M (F∪B) at qr
  change zRank Q B+zRank M H=zRank M M.E at lh
  refine ⟨⟨fH,?_⟩,qa,?_⟩
  · unfold rankLoss; rw [gU]
    omega
  · rw [p]
    exact restrict_contract_eq_contract_restrict M fH

#print axioms fullLoss_of_terminal_positive_complement
end KiwiLean.Speyer.Structure.Cells
