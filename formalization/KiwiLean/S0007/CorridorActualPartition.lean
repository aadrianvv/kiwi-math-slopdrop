import KiwiLean.S0007.CorridorGeometry
import KiwiLean.S0007.CorridorDegreeBudget

/-! Partition and degree estimate on the actual maximizing-graph vertex
type. The support graph deliberately retains the specified terminal
attachments only: it is not the graph induced by the old vertices. -/
namespace KiwiLean.S0007
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s t : V}

noncomputable def corridorInterior (p : G.Walk s t) : Finset V :=
  (range (p.length-1)).image (fun i ↦ p.getVert (i+1))

omit [Fintype V] in
@[simp] lemma mem_corridorInterior (p : G.Walk s t) (x : V) :
    x∈corridorInterior p ↔ ∃ i : ℕ, 0 < i ∧ i < p.length ∧ x = p.getVert i := by
  simp only [corridorInterior,mem_image,mem_range]
  constructor
  · rintro ⟨i,h,he⟩
    exact ⟨i+1,by omega,by omega,he.symm⟩
  · rintro ⟨i,hi,hi',he⟩
    refine ⟨i-1,by omega,?_⟩
    rw [show i-1+1=i by omega]; exact he.symm

private def walkLink (p : G.Walk s t) (x y : V) : Prop :=
  ∃ i<p.length, (x=p.getVert i ∧ y=p.getVert (i+1)) ∨ (y=p.getVert i ∧ x=p.getVert (i+1))

/-- The selected clique edges and the actual consecutive edges of p; all
other vertices are isolated. When A,B are cliques, this is the bare core. -/
def corridorSupportGraph (A B : Finset V) (p : G.Walk s t) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ((x∈A ∧ y∈A) ∨ (x∈B ∧ y∈B) ∨ walkLink p x y)
  symm := ⟨by
    intro x y h
    refine ⟨h.1.symm,?_⟩
    rcases h.2 with h|h|⟨i,hi,h⟩
    · exact Or.inl ⟨h.2,h.1⟩
    · exact Or.inr (Or.inl ⟨h.2,h.1⟩)
    · exact Or.inr (Or.inr ⟨i,hi,h.symm⟩)⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

noncomputable instance corridorSupportDec (A B : Finset V) (p : G.Walk s t) :
    DecidableRel (corridorSupportGraph A B p).Adj := fun _ _ ↦ Classical.propDecidable _

omit [Fintype V] [DecidableEq V] in
lemma corridorSupportGraph_le (A B : Finset V) (p : G.Walk s t) :
    corridorSupportGraph A B p≤G := fun _ _ h ↦ h.1

omit [Fintype V] in
/-- Every old-old extra edge really is an attachment at the first or the
last internal path vertex. Geodesicity alone rules out all other cases. -/
theorem actual_extra_contacts (A B : Finset V) (p : G.Walk s t) (hs : s∈A) (ht : t∈B)
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (hD : 3≤p.length)
    {x y : V} (hx : x∈(A∪B)∪corridorInterior p) (hy : y∈(A∪B)∪corridorInterior p)
    (he : (corridorResidual G (corridorSupportGraph A B p)).Adj x y) :
    (x∈A ∧ y=p.getVert 1) ∨ (x∈B ∧ y=p.getVert (p.length-1)) ∨
    (y∈A ∧ x=p.getVert 1) ∨ (y∈B ∧ x=p.getVert (p.length-1)) := by
  have hp : p.length=G.dist s t := le_antisymm (hmin s hs t ht) (G.dist_le p)
  have hs' (a) (ha : a∈A) (b) (hb : b∈B) (v : G.Walk a b) : p.length≤v.length :=
    (hmin a ha b hb).trans (G.dist_le v)
  let U := (A∪B)∪corridorInterior p
  let R := corridorResidual G (corridorSupportGraph A B p)
  have left {i j : V} (hia : i∈A) (hju : j∈U) (e : R.Adj i j) : j=p.getVert 1 := by
    change G.Adj i j ∧ ¬(corridorSupportGraph A B p).Adj i j at e
    rcases mem_union.mp hju with h|h
    · rcases mem_union.mp h with h|h
      · exact False.elim (e.2 ⟨e.1,Or.inl ⟨hia,h⟩⟩)
      · have d := hmin i hia j h
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr e.1] at d
        omega
    · obtain ⟨v,hv,hv',rfl⟩ := (mem_corridorInterior p j).mp h
      have d := (cluster_corridor_attachments A B p hs ht hs' v hv'.le).1 i hia e.1
      rw [show v=1 by omega]
  have right {i j : V} (hib : i∈B) (hju : j∈U) (e : R.Adj i j) : j=p.getVert (p.length-1) := by
    change G.Adj i j ∧ ¬(corridorSupportGraph A B p).Adj i j at e
    rcases mem_union.mp hju with h|h
    · rcases mem_union.mp h with h|h
      · have d := hmin j h i hib
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr e.1.symm] at d
        omega
      · exact False.elim (e.2 ⟨e.1,Or.inr (Or.inl ⟨hib,h⟩)⟩)
    · obtain ⟨v,hv,hv',rfl⟩ := (mem_corridorInterior p j).mp h
      have d := (cluster_corridor_attachments A B p hs ht hs' v hv'.le).2 i hib e.1
      rw [show v=p.length-1 by omega]
  have interior {i j : ℕ} (hi : i<p.length) (hj : j<p.length)
      (e : G.Adj (p.getVert i) (p.getVert j)) : walkLink p (p.getVert i) (p.getVert j) := by
    have ji := shortest_no_chord p hp i j hj.le e
    have ij := shortest_no_chord p hp j i hi.le e.symm
    have ne : i≠j := by rintro rfl; exact e.ne rfl
    rcases (show j=i+1 ∨ i=j+1 by omega) with h|h
    · exact ⟨i,hi,Or.inl ⟨rfl,congrArg p.getVert h⟩⟩
    · exact ⟨j,hj,Or.inr ⟨rfl,congrArg p.getVert h⟩⟩
  rcases mem_union.mp hx with hx'|hx'
  · rcases mem_union.mp hx' with h|h
    · exact Or.inl ⟨h,left h hy he⟩
    · exact Or.inr (Or.inl ⟨h,right h hy he⟩)
  · rcases mem_union.mp hy with hy'|hy'
    · rcases mem_union.mp hy' with h|h
      · exact Or.inr (Or.inr (Or.inl ⟨h,left h hx he.symm⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h,right h hx he.symm⟩))
    · obtain ⟨i,_,hi,rfl⟩ := (mem_corridorInterior p x).mp hx'
      obtain ⟨j,_,hj,rfl⟩ := (mem_corridorInterior p y).mp hy'
      exact False.elim (he.2 ⟨he.1,Or.inr (Or.inr (interior hi hj he.1))⟩)

/-- A shortest corridor partitions the vertex set into both ends, its
D−1 interior vertices, and the literal complement. -/
theorem actual_corridor_partition (A B : Finset V) (p : G.Walk s t) (hs : s∈A) (ht : t∈B)
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (hD : 0<p.length) :
    let I := corridorInterior p
    let U := (A∪B)∪I
    Disjoint A B ∧ Disjoint (A∪B) I ∧ I.card=p.length-1 ∧
      Uᶜ.card+A.card+B.card+(p.length-1)=Fintype.card V := by
  classical
  let I := corridorInterior p
  let U := (A∪B)∪I
  have ab : Disjoint A B := Finset.disjoint_left.mpr fun _ ha hb ↦ by
    have h := hmin _ ha _ hb
    rw [G.dist_self] at h; omega
  have ib : Disjoint (A∪B) I := by
    apply Finset.disjoint_left.mpr
    intro x hx hxi
    obtain ⟨i,hi,hD',rfl⟩ := (mem_corridorInterior p x).mp hxi
    rcases mem_union.mp hx with h|h
    · have a := (hmin _ h _ ht).trans (G.dist_le (p.drop i))
      rw [SimpleGraph.Walk.drop_length] at a; omega
    · have b := (hmin _ hs _ h).trans (G.dist_le (p.take i))
      rw [SimpleGraph.Walk.take_length] at b; omega
  have hp := p.isPath_of_length_eq_dist (le_antisymm (hmin s hs t ht) (G.dist_le p))
  have ic : I.card=p.length-1 := by
    change ((range (p.length-1)).image (fun i ↦ p.getVert (i+1))).card=_
    rw [Finset.card_image_of_injOn,Finset.card_range]
    intro i hi j hj eq
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have eq' : i+1=j+1 := hp.getVert_injOn (show i+1≤p.length by omega) (show j+1≤p.length by omega) eq
    omega
  have uc : U.card=A.card+B.card+I.card := by
    dsimp only [U]; rw [card_union_of_disjoint ib,card_union_of_disjoint ab]
  have count := U.card_compl_add_card
  refine ⟨ab,ib,ic,?_⟩
  change Uᶜ.card+A.card+B.card+(p.length-1)=Fintype.card V
  omega

omit [Fintype V] in
private lemma corridorInterior_neighbors [DecidableRel G.Adj] (p : G.Walk s t)
    (hp : p.length=G.dist s t) (z : V) : ((corridorInterior p).filter (G.Adj z)).card≤3 := by
  classical
  let f := fun i : Fin (p.length+1) ↦ p.getVert i
  let L := univ.filter (fun i : Fin (p.length+1) ↦ G.Adj z (p.getVert i))
  have sub : (corridorInterior p).filter (G.Adj z) ⊆ L.image f := by
    intro w hw
    obtain ⟨hwi,hzw⟩ := mem_filter.mp hw
    obtain ⟨i,_,hi,he⟩ := (mem_corridorInterior p w).mp hwi
    let j : Fin (p.length+1) := ⟨i,by omega⟩
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,he ▸ hzw⟩,he.symm⟩
  exact (card_le_card sub).trans (Finset.card_image_le.trans (shortest_neighborhood_card p hp z))

/-- The actual graph-theoretic hypotheses from canonical sealing and a
shortest A-to-B corridor imply the required full degree loss budget. -/
theorem actual_corridor_degree_budget [DecidableRel G.Adj] (A B : Finset V) (p : G.Walk s t)
    (hs : s∈A) (ht : t∈B) (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b)
    (hD : 3≤p.length) (u : ℕ)
    (hA : ∀ z∉A,(A.filter (G.Adj z)).card≤u) (hB : ∀ z∉B,(B.filter (G.Adj z)).card≤u) :
    let H := corridorSupportGraph A B p
    let r := ((A∪B)∪corridorInterior p)ᶜ.card
    (∑ x,G.degree x)≤(∑ x,H.degree x)+r*(r-1)+2*(r*(2*u+3))+4*u := by
  classical
  let I := corridorInterior p
  let U := (A∪B)∪I
  let O := Uᶜ
  let H := corridorSupportGraph A B p
  let R := corridorResidual G H
  let l := p.getVert 1
  let v := p.getVert (p.length-1)
  let T : Finset V := {l,v}
  have hp : p.length=G.dist s t := le_antisymm (hmin s hs t ht) (G.dist_le p)
  have hinj := (p.isPath_of_length_eq_dist hp).getVert_injOn
  have lne : l≠v := by
    intro eq
    have e : (1:ℕ)=p.length-1 := hinj (show 1≤p.length by omega) (show p.length-1≤p.length by omega) eq
    omega
  have lI : l∈I := (mem_corridorInterior p l).mpr ⟨1,by omega,by omega,rfl⟩
  have vI : v∈I := (mem_corridorInterior p v).mpr ⟨p.length-1,by omega,by omega,rfl⟩
  have lU : l∈U := mem_union_right _ lI
  have vU : v∈U := mem_union_right _ vI
  have htu : T⊆U := by
    intro z hz
    simp only [T,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  have tc : T.card=2 := by simp [T,lne]
  obtain ⟨_,hdis,_,_⟩ := actual_corridor_partition A B p hs ht hmin (by omega)
  have notA {z} (hz : z∈I) : z∉A := fun h ↦ Finset.disjoint_left.mp hdis (mem_union_left _ h) hz
  have notB {z} (hz : z∈I) : z∉B := fun h ↦ Finset.disjoint_left.mp hdis (mem_union_right _ h) hz
  have contacts {x y : V} (hx : x∈U) (hy : y∈U) (e : R.Adj x y) :
      (x∈A ∧ y=l) ∨ (x∈B ∧ y=v) ∨ (y∈A ∧ x=l) ∨ (y∈B ∧ x=v) :=
    actual_extra_contacts A B p hs ht hmin hD hx hy e
  have htip : ∀ x∈U,∀ y∈U,R.Adj x y → x∈T ∨ y∈T := by
    intro x hx y hy e
    rcases contacts hx hy e with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [T]
  have oldcap (z) (hz : z∈T) : (U.filter (R.Adj z)).card≤u := by
    simp only [T,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · apply (card_le_card (t:=A.filter (G.Adj l)) _).trans (hA l (notA lI))
      intro y hy
      obtain ⟨hy,e⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨?_,e.1⟩
      rcases contacts lU hy e with h|h|h|h
      · exact False.elim (notA lI h.1)
      · exact False.elim (notB lI h.1)
      · exact h.1
      · exact False.elim (lne h.2)
    · apply (card_le_card (t:=B.filter (G.Adj v)) _).trans (hB v (notB vI))
      intro y hy
      obtain ⟨hy,e⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨?_,e.1⟩
      rcases contacts vU hy e with h|h|h|h
      · exact False.elim (notA vI h.1)
      · exact False.elim (notB vI h.1)
      · exact False.elim (lne h.2.symm)
      · exact h.1
  have outsidecap (z) (hz : z∈O) : (U.filter (R.Adj z)).card≤2*u+3 := by
    have nU : z∉U := Finset.mem_compl.mp hz
    have nA : z∉A := fun ha ↦ nU (mem_union_left _ (mem_union_left _ ha))
    have nB : z∉B := fun hb ↦ nU (mem_union_left _ (mem_union_right _ hb))
    let X := A.filter (G.Adj z)
    let Y := B.filter (G.Adj z)
    let Z := I.filter (G.Adj z)
    have sub : U.filter (R.Adj z) ⊆ (X∪Y)∪Z := by
      intro w hw
      obtain ⟨hwu,e⟩ := mem_filter.mp hw
      rcases mem_union.mp hwu with h|h
      · rcases mem_union.mp h with h|h
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,e.1⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,e.1⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨h,e.1⟩)
    have bound := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    have xcap : X.card≤u := hA z nA
    have ycap : Y.card≤u := hB z nB
    have zcap : Z.card≤3 := corridorInterior_neighbors p hp z
    omega
  have budget := corridor_residual_degree_budget R O U T (by ext z;by_cases h : z∈U <;> simp [O,h])
    (Finset.disjoint_left.mpr (fun z hz h ↦ (Finset.mem_compl.mp hz) h)) htu htip (2*u+3) u outsidecap oldcap
  have degree := corridorResidual_degree G H (corridorSupportGraph_le A B p)
  change (∑ x,G.degree x)=(∑ x,H.degree x)+∑ x,R.degree x at degree
  change (∑ x,G.degree x)≤(∑ x,H.degree x)+O.card*(O.card-1)+2*(O.card*(2*u+3))+4*u
  rw [tc] at budget
  omega

/-- The remaining graph is literally the selected core, or an end has a
distinct second attachment. No isomorphism or pre-existing barbell assumed. -/
theorem actual_spanning_duplicate (A B : Finset V) (p : G.Walk s t)
    (hs : s∈A) (ht : t∈B) (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b)
    (hD : 3≤p.length) (hall : (A∪B)∪corridorInterior p=univ)
    (hneq : G≠corridorSupportGraph A B p) :
    (∃ z∈A,z≠s ∧ G.Adj z (p.getVert 1)) ∨
    (∃ z∈B,z≠t ∧ G.Adj z (p.getVert (p.length-1))) := by
  let H := corridorSupportGraph A B p
  let R := corridorResidual G H
  have exist : ∃ x y,R.Adj x y := by
    by_contra! h
    apply hneq
    apply le_antisymm _ (corridorSupportGraph_le A B p)
    intro x y hh
    by_contra nh
    exact h x y ⟨hh,nh⟩
  obtain ⟨x,y,he⟩ := exist
  have old (z) : z∈(A∪B)∪corridorInterior p := by rw [hall]; exact mem_univ z
  have left : H.Adj s (p.getVert 1) := by
    have edge := p.adj_getVert_succ (i:=0) (by omega)
    refine ⟨by simpa using edge,Or.inr (Or.inr ⟨0,by omega,Or.inl ⟨by simp,rfl⟩⟩)⟩
  have right : H.Adj t (p.getVert (p.length-1)) := by
    have endidx : p.length-1+1=p.length := by omega
    have edge := p.adj_getVert_succ (i:=p.length-1) (by omega)
    rw [endidx,SimpleGraph.Walk.getVert_length] at edge
    refine ⟨edge.symm,Or.inr (Or.inr ⟨p.length-1,by omega,Or.inr ⟨rfl,?_⟩⟩)⟩
    rw [endidx,SimpleGraph.Walk.getVert_length]
  rcases actual_extra_contacts A B p hs ht hmin hD (old x) (old y) he with
      ⟨inA,rfl⟩|⟨inB,rfl⟩|⟨inA,rfl⟩|⟨inB,rfl⟩
  · exact Or.inl ⟨x,inA,fun eq ↦ he.2 (by simpa only [eq] using left),he.1⟩
  · exact Or.inr ⟨x,inB,fun eq ↦ he.2 (by simpa only [eq] using right),he.1⟩
  · exact Or.inl ⟨y,inA,fun eq ↦ he.2 (by simpa only [eq] using left.symm),he.1.symm⟩
  · exact Or.inr ⟨y,inB,fun eq ↦ he.2 (by simpa only [eq] using right.symm),he.1.symm⟩

#print axioms actual_extra_contacts
#print axioms actual_corridor_partition
#print axioms actual_corridor_degree_budget
#print axioms actual_spanning_duplicate
end KiwiLean.S0007
