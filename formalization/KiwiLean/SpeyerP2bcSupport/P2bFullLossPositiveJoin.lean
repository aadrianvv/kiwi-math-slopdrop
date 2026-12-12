module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverCanonicalExterior

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

theorem saturated_disjointSum_left_ground (L R : Matroid E) (hd : Disjoint L.E R.E) :
    alwaysSaturated (L.disjointSum R hd) L.E := by
  apply alwaysSaturated_disjointSum_of_parts L R hd subset_union_left
  · rw [inter_self]
    exact alwaysSaturated_full _
  · rw [Set.disjoint_iff_inter_eq_empty.mp hd]
    exact alwaysSaturated_empty _

theorem allPositiveComponents_disjointSum (L R : Matroid E) (hd : Disjoint L.E R.E)
    (hL : AllPositiveComponents L) (hR : AllPositiveComponents R) :
    AllPositiveComponents (L.disjointSum R hd) := by
  let Q := L.disjointSum R hd
  have lg : Q ↾ L.E=L := restrict_disjointSum_left_explicit L R hd
  have rg : Q ↾ R.E=R := restrict_disjointSum_right_explicit L R hd
  have hs : alwaysSaturated Q L.E := saturated_disjointSum_left_ground L R hd
  have eg : Q.E=L.E∪R.E := disjointSum_ground_eq
  have eq : Q.E \ L.E=R.E := by
    rw [eg,union_comm,union_sdiff_cancel_right (Set.disjoint_iff_inter_eq_empty.mp hd.symm).subset]
  have hsR : alwaysSaturated Q R.E := eq ▸ alwaysSaturated_compl Q hs
  have pL := (terminalBlock_restrict_exterior_iff Q hs).mp (lg.symm ▸ hL)
  have pR := (terminalBlock_restrict_exterior_iff Q hsR).mp (rg.symm ▸ hR)
  intro j
  by_cases h : L.E.Nonempty ∧ R.E.Nonempty
  · have K : RankSplit (zRank Q) Q.E L.E R.E :=
      ⟨h.1,h.2,hd,eg.symm,eq ▸ saturated_rankSplit_compl Q hs⟩
    exact (terminalBlock_side_of_rankSplit Q K j).elim (pL j) (pR j)
  · rcases not_and_or.mp h with e|e
    · exact pR j (fun x hx=>by simpa [eg,not_nonempty_iff_eq_empty.mp e] using hx.choose)
    · exact pL j (fun x hx=>by simpa [eg,not_nonempty_iff_eq_empty.mp e] using hx.choose)

theorem clean_of_rankTop_nonzero' (M : Matroid E) (h : Cells.rankTop M≠0) : cleanGround M := by
  by_cases g : M.E=∅
  · intro x hx
    rw [g] at hx
    exact hx.elim
  · by_contra hn
    apply h
    rw [Cells.rankTop,actualG,ite_eq_right g,ite_eq_right hn]
    simp

theorem terminalBlock_eq_ground_of_connected (M : Matroid E) (hM : CircuitConnected M)
    (q : TerminalIdx M) : terminalBlock M q=M.E := by
  induction q using Quotient.inductionOn with
  | _ x =>
    ext y
    refine ⟨fun h=>h.choose,fun hy=>?_⟩
    rw [terminalBlock_at_iff]
    by_cases eq : y=x.val
    · exact Or.inl eq
    · exact Or.inr (hM y hy x.val x.property eq)

theorem fullLoss_positiveRayGroup_of_factors (M : Matroid E) {X H : Set E}
    (hH : ReceiverGroundGood M H) (hX : FullLoss M (M.E \ H) H X)
    (hne : X.Nonempty) (hres : intrinsicReserve (M ↾ X)≠0)
    (hpos : AllPositiveComponents ((M ↾ H) ／ X))
    (hwt : Cells.rankTop ((M ↾ H) ／ X)≠0) :
    PositiveRayGroup M X := by
  let L := (M ↾ H) ／ X
  let R := M ／ H
  have hR : AllPositiveComponents R := by
    intro q
    have e : terminalBlock R q=R.E := terminalBlock_eq_ground_of_connected R hH.2.2.2.1 q
    have K := hH.2.2.2.2.2
    rw [e]
    change 0<zCard (M ／ H).E-2*zRank (M ／ H) (M ／ H).E
    unfold rankDeficit at K
    omega
  have cl := clean_of_rankTop_nonzero' L hwt
  have cr := clean_of_rankTop_nonzero' R hH.2.2.2.2.1
  have hs : X⊂M.E := hX.1.trans_ssubset hH.2.1
  have e := fullLoss_balanced_factor_zRank M hX disjoint_sdiff_right
    (by rw [union_comm,sdiff_union_of_subset hH.2.1.subset])
  dsimp only at e
  have d : Disjoint L.E R.E := by rw [contract_ground,restrict_ground_eq,contract_ground]
                                  exact disjoint_sdiff_right.mono_left sdiff_subset
  change M ／ X=L.disjointSum R d at e
  have c : cleanGround (M ／ X) := e.symm ▸ clean_disjointSum_of_factors L R d cl cr
  refine ⟨hne,hs,flat_of_contract_nonloops M hs.subset (fun i hi=>(c i hi).1),hres,?_,?_⟩
  · rw [e,rankTop_disjointSum_clean_allow_empty L R d (e ▸ c)]
    exact mul_ne_zero hwt hH.2.2.2.2.1
  · rw [e]
    exact allPositiveComponents_disjointSum L R d hpos hR

#print axioms fullLoss_positiveRayGroup_of_factors
end KiwiLean.Speyer.Structure.Penultimate
