module

public import KiwiLean.SpeyerP2bcSupport.P2cFiveShoreTypes
public import KiwiLean.SpeyerP2bcSupport.P2cRankSixMaskInstances

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure KiwiLean.Speyer Matroid Set
open scoped Classical ENat BigOperators
variable {E : Type} [Fintype E]

theorem same_shore_triple_rank_upper (M : Matroid E) {X : Set E} {a b c : E}
    (_hab : a≠b) (_hac : a≠c) (_d : Disjoint X ({a,b,c}:Set E))
    (h₁ : M.IsCircuit (({a,b}:Set E)∪X)) (h₂ : M.IsCircuit (({a,c}:Set E)∪X)) :
    zRank M (({a,b,c}:Set E)∪X)≤ zRank M X+1 := by
  have br : b∈M.closure (insert a X) := by
    have H := h₁.mem_closure_sdiff_singleton_of_mem (show b∈({a,b}:Set E)∪X from Or.inl (by simp))
    exact M.closure_subset_closure (by
      intro i hi
      rcases hi.1 with h|h
      · rcases (show i=a ∨ i=b by simpa using h) with e|e
        · exact Or.inl e
        · exact False.elim (hi.2 e)
      · exact Or.inr h) H
  have cr : c∈M.closure (insert a X) := by
    have H := h₂.mem_closure_sdiff_singleton_of_mem (show c∈({a,c}:Set E)∪X from Or.inl (by simp))
    exact M.closure_subset_closure (by
      intro i hi
      rcases hi.1 with h|h
      · rcases (show i=a ∨ i=c by simpa using h) with e|e
        · exact Or.inl e
        · exact False.elim (hi.2 e)
      · exact Or.inr h) H
  have g : insert a X⊆M.E := by
    have H : insert a X⊆({a,b}:Set E)∪X := insert_subset (Or.inl (by simp)) subset_union_right
    exact H.trans h₁.subset_ground
  have sub : (({a,b,c}:Set E)∪X)⊆M.closure (insert a X) := by
    intro i hi
    rcases hi with h|h
    · rcases (show i=a ∨ i=b ∨ i=c by simpa using h) with eq|eq|eq
      · exact eq.symm ▸ M.mem_closure_of_mem (mem_insert _ _) g
      · exact eq.symm ▸ br
      · exact eq.symm ▸ cr
    · exact M.mem_closure_of_mem (mem_insert_of_mem _ h) g
  have H := zRank_mono M sub
  have J : zRank M (M.closure (insert a X))=zRank M (insert a X) := by simp [zRank]
  rw [J] at H
  exact H.trans (zRank_insert_upper M a X)

theorem equal_two_short_shores_impossible {M : Matroid E} {C : Set E} {a b c : E}
    (hC : M.IsCircuit C) (h5 : C.ncard=5) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hA : M.Indep ({a,b,c}:Set E)) (hd : Disjoint C ({a,b,c}:Set E))
    (hUnion : zRank M (C∪({a,b,c}:Set E))=5)
    (p : FiveShore M C {a,b}) (q : FiveShore M C {a,c}) :
    p.S≠q.S := by
  intro eq
  have h₁ := same_shore_triple_rank_upper M hab hac (hd.mono_left p.sc) p.short (eq.symm ▸ q.short)
  have h₂ := same_shore_triple_rank_upper M hab hac (hd.mono_left (sdiff_subset : C\p.S⊆C))
    p.long (eq.symm ▸ q.long)
  have hT : (C\p.S).ncard=3 := by
    have H := ncard_sdiff_add_ncard_of_subset p.sc
    have h := p.card
    omega
  have hsI : M.Indep p.S := hC.ssubset_indep (p.sc.ssubset_of_ne (by intro h; have K:=p.card; rw [h] at K; omega))
  have htI : M.Indep (C\p.S) := hC.ssubset_indep (sdiff_subset.ssubset_of_ne (by intro h; rw [h] at hT; omega))
  have R₁ : zRank M p.S=2 := by rw [←KiwiLean.Speyer.Penultimate.zCard_indep_eq_zRank hsI,zCard_ncard,p.card]; rfl
  have R₂ : zRank M (C\p.S)=3 := by rw [←KiwiLean.Speyer.Penultimate.zCard_indep_eq_zRank htI,zCard_ncard,hT]; rfl
  have R₃ : zRank M ({a,b,c}:Set E)=3 := by
    rw [←KiwiLean.Speyer.Penultimate.zCard_indep_eq_zRank hA,zCard_ncard,ncard_insert_of_notMem (by simp [hab,hac]),ncard_pair hbc]
    rfl
  let A : Set E := {a,b,c}
  have Hi : (A∪p.S)∩(A∪(C\p.S))=A := by
    rw [←Set.union_inter_distrib_left,disjoint_sdiff_right.inter_eq,union_empty]
  have Hu : (A∪p.S)∪(A∪(C\p.S))=C∪A := by
    ext x; simp only [mem_union,mem_sdiff]
    have H : x∈p.S→x∈C := fun h=> p.sc h
    tauto
  have K := zRank_submod M (A∪p.S) (A∪(C\p.S))
  rw [Hi,Hu,hUnion] at K
  change zRank M A=3 at R₃
  change zRank M (A∪p.S)≤ zRank M p.S+1 at h₁
  change zRank M (A∪(C\p.S))≤ zRank M (C\p.S)+1 at h₂
  omega

#print axioms equal_two_short_shores_impossible
end KiwiLean.Speyer.Structure.Cells
