import KiwiLean.R552.Matching
import KiwiLean.R549.FiniteCounting

/-! # Bridge to Mathlib's matching subgraphs and to the line graph -/

set_option autoImplicit false

open Finset
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}

def IsMatching.subgraph [DecidableEq V] (hM : IsMatching G M) : G.Subgraph where
  verts := covered M
  Adj u v := s(u,v) ∈ M
  adj_sub := fun he => hM.1 _ he
  edge_vert := fun he => mem_covered.mpr ⟨_,he,by simp⟩
  symm := ⟨fun _ _ he => Sym2.eq_swap ▸ he⟩

@[simp] theorem IsMatching.subgraph_edgeSet [DecidableEq V] (hM : IsMatching G M) :
    hM.subgraph.edgeSet = (M : Set (Sym2 V)) := by
  ext ⟨u,v⟩
  rw [SimpleGraph.Subgraph.mem_edgeSet]
  rfl

theorem IsMatching.subgraph_isMatching [DecidableEq V] (hM : IsMatching G M) :
    hM.subgraph.IsMatching := by
  intro v hv
  obtain ⟨e,he,hv⟩ := mem_covered.mp hv
  obtain ⟨u,rfl⟩ := Sym2.mem_iff_exists.mp hv
  refine ⟨u,he,fun w hw => ?_⟩
  have heq : s(v,w) = s(v,u) := hM.eq_of_incident hw he (v := v) (by simp) (by simp)
  rcases Sym2.eq_iff.mp heq with heq | heq
  · exact heq.2
  · exact heq.2.trans heq.1

theorem isMatching_of_subgraph {N : G.Subgraph} (hN : N.IsMatching)
    (hM : (M : Set (Sym2 V)) = N.edgeSet) : IsMatching G M := by
  refine ⟨fun e he => N.edgeSet_subset (hM ▸ he),?_⟩
  intro e he f hf hn v hv hw
  obtain ⟨a,rfl⟩ := Sym2.mem_iff_exists.mp hv
  obtain ⟨b,rfl⟩ := Sym2.mem_iff_exists.mp hw
  have he' : N.Adj v a := SimpleGraph.Subgraph.mem_edgeSet.mp (hM ▸ he)
  have hf' : N.Adj v b := SimpleGraph.Subgraph.mem_edgeSet.mp (hM ▸ hf)
  exact hn (congrArg (fun z => s(v,z)) (hN.eq_of_adj_left he' hf'))

theorem subgraph_verts_eq_covered [DecidableEq V] {N : G.Subgraph} (hN : N.IsMatching)
    (hM : (M : Set (Sym2 V)) = N.edgeSet) : N.verts = (covered M : Set V) := by
  rw [hN.verts_eq_biUnion_edgeSet,← hM]
  ext v
  simp [mem_covered]

def fromSubgraph [Finite V] (N : G.Subgraph) (hN : N.IsMatching) : Matching G := by
  let f := (Set.toFinite N.edgeSet).toFinset
  exact ⟨f,isMatching_of_subgraph hN (Set.Finite.coe_toFinset _)⟩

def subgraphEquiv [Finite V] [DecidableEq V] (G : SimpleGraph V) :
    Matching G ≃ {N : G.Subgraph // N.IsMatching} where
  toFun M := ⟨M.2.subgraph,M.2.subgraph_isMatching⟩
  invFun N := fromSubgraph N.1 N.2
  left_inv M := by
    apply Subtype.ext
    apply Finset.coe_injective
    change ((Set.toFinite M.2.subgraph.edgeSet).toFinset : Set (Sym2 V)) = M.val
    rw [Set.Finite.coe_toFinset,IsMatching.subgraph_edgeSet]
  right_inv N := by
    apply Subtype.ext
    apply SimpleGraph.Subgraph.IsMatching.injOn_edgeSet
    · exact (fromSubgraph N.1 N.2).2.subgraph_isMatching
    · exact N.2
    rw [IsMatching.subgraph_edgeSet]
    exact Set.Finite.coe_toFinset _

/-- Count by Mathlib matching subgraphs, weighted by the number of edges. -/
theorem matchingCount_eq_subgraphs [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) :
    matchingCount G k = Nat.card {N : G.Subgraph // N.IsMatching ∧ N.edgeSet.ncard = k} := by
  apply Nat.card_congr
  refine (Equiv.subtypeSubtypeEquivSubtypeInter (fun M : Finset (Sym2 V) => IsMatching G M)
    (fun M => M.card = k)).symm.trans ?_
  refine ((subgraphEquiv G).subtypeEquiv
    (p := fun M : Matching G => M.1.card = k)
    (q := fun N : {N : G.Subgraph // N.IsMatching} => N.1.edgeSet.ncard = k)
    (fun M => ?_)).trans (Equiv.subtypeSubtypeEquivSubtypeInter (fun N : G.Subgraph => N.IsMatching)
      (fun N => N.edgeSet.ncard = k))
  change M.1.card = k ↔ M.2.subgraph.edgeSet.ncard = k
  rw [IsMatching.subgraph_edgeSet, Set.ncard_coe_finset]

/-- A literal independent set in the line graph of the given graph. -/
def fromIndependent [DecidableEq V] (S : Finset G.edgeSet)
    (hS : G.lineGraph.IsIndepSet (S : Set G.edgeSet)) : Matching G := by
  let M := S.map ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨M,?_⟩
  constructor
  · intro e he
    obtain ⟨f,_,rfl⟩ := Finset.mem_map.mp he
    exact f.property
  · intro e he f hf hne v hve hvf
    obtain ⟨e',he',rfl⟩ := Finset.mem_map.mp he
    obtain ⟨f',hf',rfl⟩ := Finset.mem_map.mp hf
    have hn' : e' ≠ f' := fun same => hne (congrArg Subtype.val same)
    exact hS he' hf' hn' (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hn',v,hve,hvf⟩)

def toLineSet [DecidableRel G.Adj] (M : Matching G) : Finset G.edgeSet :=
  M.val.subtype (· ∈ G.edgeSet)

theorem toLineSet_indep [DecidableRel G.Adj] (M : Matching G) :
    G.lineGraph.IsIndepSet (toLineSet M : Set G.edgeSet) := by
  intro e he f hf hn ha
  obtain ⟨_,v,hve,hvf⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp ha
  exact M.2.2 (Finset.mem_subtype.mp he) (Finset.mem_subtype.mp hf)
    (fun h => hn (Subtype.ext h)) hve hvf

theorem lineSet_card [DecidableRel G.Adj] (M : Matching G) :
    (toLineSet M).card = M.val.card := by
  rw [toLineSet, Finset.card_subtype, Finset.filter_true_of_mem]
  exact M.2.1

def lineEquiv (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V] (k : ℕ) :
    SizedMatching G k ≃ {S : Finset G.edgeSet // G.lineGraph.IsNIndepSet k S} where
  toFun M := ⟨toLineSet ⟨M.1,M.2.1⟩,
    ⟨toLineSet_indep _,(lineSet_card _).trans M.2.2⟩⟩
  invFun S :=
    let M := fromIndependent S.1 S.2.isIndepSet
    ⟨M.1,M.2, (Finset.card_map _).trans S.2.card_eq⟩
  left_inv M := by
    apply Subtype.ext
    ext e
    simp only [fromIndependent,toLineSet,Finset.mem_map,Finset.mem_subtype,Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨f,h,e'⟩ => e' ▸ h,fun h => ⟨⟨e,M.2.1.1 _ h⟩,h,rfl⟩⟩
  right_inv S := by
    apply Subtype.ext
    ext e
    simp only [fromIndependent,toLineSet,Finset.mem_subtype,Finset.mem_map,Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨f,h,he⟩ => (Subtype.ext he : f = e) ▸ h,fun h => ⟨e,h,rfl⟩⟩

theorem matchingCount_eq_lineGraph [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    letI : DecidableEq V := Classical.decEq _
    letI : DecidableRel G.Adj := Classical.decRel _
    letI : DecidableRel G.lineGraph.Adj := Classical.decRel _
    letI : Fintype G.edgeSet := G.fintypeEdgeSet
    matchingCount G k = KiwiLean.R549.independentSetCount G.lineGraph k := by
  classical
  rw [KiwiLean.R549.independentSetCount_eq_card_indepSetFinset]
  calc
    _ = Nat.card (↑(G.lineGraph.indepSetFinset k) : Type _) :=
      Nat.card_congr ((lineEquiv G k).trans (Equiv.subtypeEquivRight
        (fun _ => G.lineGraph.mem_indepSetFinset_iff.symm)))
    _ = _ := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]

end KiwiLean.R552
