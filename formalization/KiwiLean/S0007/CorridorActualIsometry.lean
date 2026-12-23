import KiwiLean.S0007.CorridorActualPartition
import KiwiLean.S0007.CorridorRelabel
import KiwiLean.S0007.ComponentResistances
import KiwiLean.S0007.BridgeInsertion

/-! Concrete coordinate labels for the old core, including every individual
interior path point. The map is a genuine bijection, not a dimension/cardinality
argument. The first-bridge network agrees on every old pair of vertices. -/
namespace KiwiLean.S0007
open Finset Electrical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s t : V}

/-- The actual labels used by the joined barbell network. -/
def corridorLabel (A B : Finset V) (p : G.Walk s t) (m : ℕ) : ((A⊕Fin (m+1))⊕B)→V :=
  Sum.elim (Sum.elim Subtype.val (fun j ↦ p.getVert (j.val+1))) Subtype.val

/-- The interior labels are the actual path vertices; the two ends retain
their actual vertex identities. Omitted labels are untouched. -/
theorem corridor_label_bijections (A B : Finset V) (p : G.Walk s t) (hs : s∈A) (ht : t∈B)
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (m : ℕ) (hD : p.length=m+2) :
    let U := (A∪corridorInterior p)∪B
    let L := (A⊕Fin (m+1))⊕B
    ∃ (old : L ≃ U) (all : (L⊕{v : V // v∉U}) ≃ V),
      (∀ i,(old i : V)=corridorLabel A B p m i) ∧
      (∀ i,all (.inl i)=corridorLabel A B p m i) ∧ ∀ z,all (.inr z)=z.val := by
  classical
  let I := corridorInterior p
  let U := (A∪I)∪B
  obtain ⟨ab,hI,_,_⟩ := actual_corridor_partition A B p hs ht hmin (by omega)
  have ai : Disjoint A I := by
    apply Finset.disjoint_left.mpr
    intro x hxa hxi
    exact Finset.disjoint_left.mp hI (mem_union_left _ hxa) hxi
  have aib : Disjoint (A∪I) B := by
    apply Finset.disjoint_left.mpr
    intro x hxa hxb
    rcases mem_union.mp hxa with h|h
    · exact Finset.disjoint_left.mp ab h hxb
    · exact Finset.disjoint_left.mp hI (mem_union_right _ hxb) h
  have path := p.isPath_of_length_eq_dist (le_antisymm (hmin s hs t ht) (G.dist_le p))
  let mid (j : Fin (m+1)) : I := ⟨p.getVert (j.val+1),(mem_corridorInterior p _).mpr
    ⟨j.val+1,by omega,by have := j.isLt; omega,rfl⟩⟩
  have inj : Function.Injective mid := by
    intro i j h
    have hi := i.isLt
    have hj := j.isLt
    have he := congrArg Subtype.val h
    have d : i.val+1=j.val+1 := path.getVert_injOn (show i.val+1≤p.length by omega) (show j.val+1≤p.length by omega) he
    apply Fin.ext; omega
  have sur : Function.Surjective mid := by
    intro z
    obtain ⟨i,hi,hi',he⟩ := (mem_corridorInterior p z).mp z.property
    let j : Fin (m+1) := ⟨i-1,by omega⟩
    refine ⟨j,Subtype.ext ?_⟩
    change p.getVert (i-1+1)=z.val
    rw [show i-1+1=i by omega]; exact he.symm
  let M := Equiv.ofBijective mid ⟨inj,sur⟩
  let F := ((Equiv.refl A).sumCongr M).trans (Equiv.Finset.union A I ai)
  let old := (F.sumCongr (Equiv.refl B)).trans (Equiv.Finset.union (A∪I) B aib)
  let all := (old.sumCongr (Equiv.refl _)).trans (Equiv.sumCompl (fun v : V ↦ v∈U))
  have coeold (i) : (old i : V)=corridorLabel A B p m i := by
    rcases i with (a|j)|b <;> rfl
  exact ⟨old,all,coeold,fun i ↦ coeold i,fun _ ↦ rfl⟩

omit [Fintype V] [DecidableEq V] in
private lemma core_left {A B : Finset V} (hA : G.IsClique (A : Set V)) (p : G.Walk s t) (a b : A) :
    (corridorSupportGraph A B p).Adj a b ↔ a≠b := by
  constructor
  · intro h eq; subst b; exact h.1.ne rfl
  · intro h
    have ne : a.val≠b.val := fun e ↦ h (Subtype.ext e)
    exact ⟨hA a.property b.property ne,Or.inl ⟨a.property,b.property⟩⟩

omit [Fintype V] [DecidableEq V] in
private lemma core_right {A B : Finset V} (hB : G.IsClique (B : Set V)) (p : G.Walk s t) (a b : B) :
    (corridorSupportGraph A B p).Adj a b ↔ a≠b := by
  constructor
  · intro h eq; subst b; exact h.1.ne rfl
  · intro h
    have ne : a.val≠b.val := fun e ↦ h (Subtype.ext e)
    exact ⟨hB a.property b.property ne,Or.inr (Or.inl ⟨a.property,b.property⟩)⟩

omit [Fintype V] in
/-- Exact adjacency across the left and right bridge (not merely inclusion
for Rayleigh). In the middle we recover exactly the real path graph. -/
theorem corridor_core_adjacencies (A B : Finset V) (p : G.Walk s t) (hs : s∈A) (ht : t∈B)
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (m : ℕ) (hD : p.length=m+2) :
    let H := corridorSupportGraph A B p
    let P (i : Fin (m+1)) := p.getVert (i.val+1)
    (∀ a∈A,∀ b∈B,¬H.Adj a b) ∧
    (∀ a∈A,∀ i : Fin (m+1),H.Adj a (P i) ↔ a=s ∧ i=0) ∧
    (∀ b∈B,∀ i : Fin (m+1),H.Adj (P i) b ↔ i=Fin.last m ∧ b=t) ∧
    (∀ i j : Fin (m+1), H.Adj (P i) (P j) ↔ (SimpleGraph.pathGraph (m+1)).Adj i j) := by
  classical
  let H := corridorSupportGraph A B p
  let P (i : Fin (m+1)) := p.getVert (i.val+1)
  have hp := le_antisymm (hmin s hs t ht) (G.dist_le p)
  have path := (p.isPath_of_length_eq_dist hp).getVert_injOn
  have ineq {i j : ℕ} (hi : i≤p.length) (hj : j≤p.length) (e : p.getVert i=p.getVert j) : i=j :=
    path hi hj e
  have lpos {j : ℕ} (hj : j≤p.length) (ha : p.getVert j∈A) : j=0 := by
    have h := (hmin _ ha t ht).trans (G.dist_le (p.drop j))
    rw [SimpleGraph.Walk.drop_length] at h; omega
  have rpos {j : ℕ} (hj : j≤p.length) (hb : p.getVert j∈B) : j=p.length := by
    have h := (hmin s hs _ hb).trans (G.dist_le (p.take j))
    rw [SimpleGraph.Walk.take_length] at h; omega
  have middleA (i : Fin (m+1)) : P i∉A := by
    intro h
    have hi := i.isLt
    have h' := lpos (j:=i.val+1) (by omega) h
    omega
  have middleB (i : Fin (m+1)) : P i∉B := by
    intro h
    have hi := i.isLt
    have h' := rpos (j:=i.val+1) (by omega) h
    omega
  have step (i : ℕ) (hi : i<p.length) : H.Adj (p.getVert i) (p.getVert (i+1)) :=
    ⟨p.adj_getVert_succ hi,Or.inr (Or.inr ⟨i,hi,Or.inl ⟨rfl,rfl⟩⟩)⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha b hb he
    have h := hmin a ha b hb
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr he.1] at h; omega
  · intro a ha i
    have hi := i.isLt
    constructor
    · intro he
      rcases he.2 with h|h|⟨j,hj,h|h⟩
      · exact False.elim (middleA i h.2)
      · exact False.elim (middleB i h.2)
      · have hk := lpos hj.le (h.1 ▸ ha)
        have e := ineq (i:=i.val+1) (j:=j+1) (by omega) (by omega) h.2
        exact ⟨by simpa only [hk,SimpleGraph.Walk.getVert_zero] using h.1,by apply Fin.ext; change _=0;omega⟩
      · have hk := lpos (j:=j+1) (by omega) (h.2 ▸ ha)
        omega
    · rintro ⟨rfl,rfl⟩
      simpa only [P,Fin.val_zero,Nat.zero_add,SimpleGraph.Walk.getVert_zero] using step 0 (by omega)
  · intro b hb i
    have hi := i.isLt
    constructor
    · intro he
      rcases he.2 with h|h|⟨j,hj,h|h⟩
      · exact False.elim (middleA i h.1)
      · exact False.elim (middleB i h.1)
      · have hk := rpos (j:=j+1) (by omega) (h.2 ▸ hb)
        have e := ineq (i:=i.val+1) (j:=j) (by omega) hj.le h.1
        exact ⟨by apply Fin.ext;change _=m;omega,
          by simpa only [hk,SimpleGraph.Walk.getVert_length] using h.2⟩
      · have hk := rpos hj.le (h.1 ▸ hb)
        omega
    · rintro ⟨rfl,rfl⟩
      have h := step (m+1) (by omega)
      simpa only [P,Fin.val_last,show m+1+1=p.length by omega,SimpleGraph.Walk.getVert_length] using h
  · intro i j
    have hi := i.isLt
    have hj := j.isLt
    rw [SimpleGraph.pathGraph_adj]
    constructor
    · intro h
      have a := shortest_no_chord p hp (i.val+1) (j.val+1) (by omega) h.1
      have b := shortest_no_chord p hp (j.val+1) (i.val+1) (by omega) h.1.symm
      have n : i.val≠j.val := by
        intro e
        exact h.1.ne (congrArg (fun z : ℕ ↦ p.getVert (z+1)) e)
      omega
    · rintro (e|e)
      · have h := step (i.val+1) (by omega)
        change H.Adj (p.getVert (i.val+1)) (p.getVert (j.val+1))
        rwa [show i.val+1+1=j.val+1 by omega] at h
      · have h := (step (j.val+1) (by omega)).symm
        change H.Adj (p.getVert (i.val+1)) (p.getVert (j.val+1))
        rwa [show j.val+1+1=i.val+1 by omega] at h

section Conductance
variable {X Y Z : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z]
private lemma joinLL (N : Network X) (K : Network Y) (a : X) (b : Y) (i j : X) :
    (unitJoin N K a b).c (.inl i) (.inl j)=N.c i j := rfl
private lemma joinRR (N : Network X) (K : Network Y) (a : X) (b : Y) (i j : Y) :
    (unitJoin N K a b).c (.inr i) (.inr j)=K.c i j := rfl
private lemma joinLR (N : Network X) (K : Network Y) (a : X) (b : Y) (i : X) (j : Y) :
    (unitJoin N K a b).c (.inl i) (.inr j)=if i=a ∧ j=b then 1 else 0 := rfl
private lemma joinRL (N : Network X) (K : Network Y) (a : X) (b : Y) (i : Y) (j : X) :
    (unitJoin N K a b).c (.inr i) (.inl j)=if i=b ∧ j=a then 1 else 0 := rfl

/-- The two-parenthesization switch is literal equality of every
conductance: useful for applying first-bridge certificates and the native
left-parenthesized joined barbell objective to the same actual graph. -/
theorem first_bridge_rebracket (A : Network X) (P : Network Y) (B : Network Z)
    (a : X) (u v : Y) (b : Z) (i j : X⊕(Y⊕Z)) :
    (unitJoin A (unitJoin P B v b) a (.inl u)).c i j =
      (insertMiddle A B P a b u v).c ((Equiv.sumAssoc X Y Z).symm i) ((Equiv.sumAssoc X Y Z).symm j) := by
  rcases i with i|(i|i) <;> rcases j with j|(j|j) <;>
    simp [insertMiddle,joinLL,joinRR,joinLR,joinRL]
end Conductance

/-- Subtype clique network with an explicit vertex to cover nonemptiness. -/
noncomputable def occupiedClique (S : Finset V) (x : S) : Network S := by
  let : Nonempty S := ⟨x⟩
  exact completeNetwork S

omit [Fintype V] in
private lemma occupiedClique_c (S : Finset V) (x i j : S) :
    (occupiedClique S x).c i j = if i≠j then 1 else 0 := rfl

abbrev corridorMiddle (m : ℕ) := ofGraph (SimpleGraph.pathGraph (m+1)) (SimpleGraph.connected_pathGraph_add_one m)

/-- The two clique vertex types are exactly the original sets, and each
of the m+1 middle indices is an actual distinct internal path vertex. -/
noncomputable def corridorJoined (A B : Finset V) (a : A) (b : B) (m : ℕ) :=
  insertMiddle (occupiedClique A a) (occupiedClique B b) (corridorMiddle m) a b 0 (Fin.last m)

omit [Fintype V] in
/-- Every conductance of the bare joined network is exactly the corresponding
actual edge indicator on the original graph; there are no extra assumptions
on ignored terminal attachments or omitted vertices. -/
theorem corridor_joined_conductance (A B : Finset V) (p : G.Walk s t) (hs : s∈A) (ht : t∈B)
    (hsC : G.IsClique (A : Set V)) (htC : G.IsClique (B : Set V))
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (m : ℕ) (hD : p.length=m+2)
    (i j : (A⊕Fin (m+1))⊕B) :
    (corridorJoined A B ⟨s,hs⟩ ⟨t,ht⟩ m).c i j =
      if (corridorSupportGraph A B p).Adj (corridorLabel A B p m i) (corridorLabel A B p m j) then 1 else 0 := by
  classical
  let H := corridorSupportGraph A B p
  let P (i : Fin (m+1)) := p.getVert (i.val+1)
  obtain ⟨noAB,al,br,md⟩ := corridor_core_adjacencies A B p hs ht hmin m hD
  have la (a : A) (j : Fin (m+1)) : H.Adj (P j) a ↔ j=0 ∧ a=⟨s,hs⟩ := by
    rw [H.adj_comm,al a a.property]
    simp only [Subtype.ext_iff]; exact and_comm
  have ar (a : A) (j : Fin (m+1)) : H.Adj a (P j) ↔ a=⟨s,hs⟩ ∧ j=0 := by
    simpa only [Subtype.ext_iff] using al a a.property j
  have rb (b : B) (j : Fin (m+1)) : H.Adj b (P j) ↔ b=⟨t,ht⟩ ∧ j=Fin.last m := by
    rw [H.adj_comm,br b b.property]
    simp only [Subtype.ext_iff]; exact and_comm
  have fr (b : B) (j : Fin (m+1)) : H.Adj (P j) b ↔ j=Fin.last m ∧ b=⟨t,ht⟩ := by
    simpa only [Subtype.ext_iff] using br b b.property j
  have noBA (b : B) (a : A) : ¬ H.Adj b a := fun e ↦ noAB a a.property b b.property e.symm
  have middle (j k : Fin (m+1)) : (corridorMiddle m).c j k = if H.Adj (P j) (P k) then 1 else 0 := by
    change (if (SimpleGraph.pathGraph (m+1)).Adj j k then (1:ℝ) else 0)=_
    have hi : H.Adj (P j) (P k) ↔ (SimpleGraph.pathGraph (m+1)).Adj j k := md j k
    by_cases h : (SimpleGraph.pathGraph (m+1)).Adj j k
    · simp [h,hi.mpr h]
    · have hnot : ¬ H.Adj (P j) (P k) := fun hh ↦ h (hi.mp hh)
      simp only [ite_eq_right h,ite_eq_right hnot]
  rcases i with (i|i)|i <;> rcases j with (j|j)|j
  · change (occupiedClique A ⟨s,hs⟩).c i j=if H.Adj i j then 1 else 0
    have hh : H.Adj i j ↔ i≠j := core_left hsC p i j
    simp only [occupiedClique_c,hh]
  · change (if i=⟨s,hs⟩ ∧ j=0 then (1:ℝ) else 0)=if H.Adj i (P j) then 1 else 0
    simp only [ar]
  · simp [corridorJoined,insertMiddle,joinLR,corridorLabel,noAB i i.property j j.property]
  · change (if i=0 ∧ j=⟨s,hs⟩ then (1:ℝ) else 0)=if H.Adj (P i) j then 1 else 0
    simp only [la]
  · exact middle i j
  · change (if (Sum.inr i : A⊕Fin (m+1))=Sum.inr (Fin.last m) ∧ j=⟨t,ht⟩ then (1:ℝ) else 0)=
      if H.Adj (P i) j then 1 else 0
    simp only [Sum.inr.injEq,fr]
  · change (if i=⟨t,ht⟩ ∧ (Sum.inl j : A⊕Fin (m+1))=Sum.inr (Fin.last m) then (1:ℝ) else 0)=
      if H.Adj i j then 1 else 0
    simp [noBA i j]
  · change (if i=⟨t,ht⟩ ∧ (Sum.inr j : A⊕Fin (m+1))=Sum.inr (Fin.last m) then (1:ℝ) else 0)=
      if H.Adj i (P j) then 1 else 0
    simp only [Sum.inr.injEq,rb]
  · change (occupiedClique B ⟨t,ht⟩).c i j=if H.Adj i j then 1 else 0
    have hh : H.Adj i j ↔ i≠j := core_right htC p i j
    simp only [occupiedClique_c,hh]

/-- The bijection extends to *all* original vertices, with uncovered
vertices represented by themselves. Old first-edge conductances pull back
exactly from H and monotonically from G. -/
theorem actual_first_edge_retyping [DecidableRel G.Adj] (A B : Finset V) (p : G.Walk s t)
    (hs : s∈A) (ht : t∈B) (hsC : G.IsClique (A : Set V)) (htC : G.IsClique (B : Set V))
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (m : ℕ) (hD : p.length=m+2) :
    let U := (A∪corridorInterior p)∪B
    let L := A⊕(Fin (m+1)⊕B)
    let J := unitJoin (occupiedClique A ⟨s,hs⟩)
      (unitJoin (corridorMiddle m) (occupiedClique B ⟨t,ht⟩) (Fin.last m) ⟨t,ht⟩)
      ⟨s,hs⟩ (.inl 0)
    ∃ e : (L⊕{v : V // v∉U})≃V,
      (∀ z,e (.inr z)=z.val) ∧ (∀ i j,J.c i j=
        if (corridorSupportGraph A B p).Adj (e (.inl i)) (e (.inl j)) then 1 else 0) ∧
      ∀ i j, J.c i j ≤ (if G.Adj (e (.inl i)) (e (.inl j)) then 1 else 0) := by
  obtain ⟨_,all,_,hall,ho⟩ := corridor_label_bijections A B p hs ht hmin m hD
  let e := (((Equiv.sumAssoc A (Fin (m+1)) B).symm).sumCongr (Equiv.refl _)).trans all
  let J := unitJoin (occupiedClique A ⟨s,hs⟩)
    (unitJoin (corridorMiddle m) (occupiedClique B ⟨t,ht⟩) (Fin.last m) ⟨t,ht⟩)
    ⟨s,hs⟩ (.inl 0)
  have exactC (i j) : J.c i j=if (corridorSupportGraph A B p).Adj (e (.inl i)) (e (.inl j)) then 1 else 0 := by
    change J.c i j=if (corridorSupportGraph A B p).Adj
      (all (.inl ((Equiv.sumAssoc A (Fin (m+1)) B).symm i)))
      (all (.inl ((Equiv.sumAssoc A (Fin (m+1)) B).symm j))) then 1 else 0
    rw [hall,hall]
    exact (first_bridge_rebracket _ _ _ _ _ _ _ i j).trans
      (corridor_joined_conductance A B p hs ht hsC htC hmin m hD _ _)
  refine ⟨e,ho,exactC,fun i j ↦ ?_⟩
  rw [exactC]
  by_cases hh : (corridorSupportGraph A B p).Adj (e (.inl i)) (e (.inl j))
  · have raw := (corridorSupportGraph_le A B p) hh
    simp [hh,raw]
  · simp only [ite_eq_right hh]
    split <;> norm_num

/-- A concrete model graph, whose edges are exactly the positive
conductance pairs of the joined complete/path/complete unit network. -/
noncomputable def corridorJoinedGraph (A B : Finset V) (a : A) (b : B) (m : ℕ) :
    SimpleGraph ((A⊕Fin (m+1))⊕B) where
  Adj i j := i≠j ∧ 0<(corridorJoined A B a b m).c i j
  symm := ⟨fun i j h ↦ ⟨h.1.symm,(corridorJoined A B a b m).symm i j ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- If the corridor spans and the switch has eliminated extra edges, the
*original graph* is isomorphic to the concrete joined barbell, with every
path vertex sent to the specified geodesic position. The actual Kemeny
values agree at every choice of starting vertex. -/
theorem actual_spanning_barbell_isomorphism [Nontrivial V] [DecidableRel G.Adj]
    (hG : G.Connected) (A B : Finset V) (p : G.Walk s t) (hs : s∈A) (ht : t∈B)
    (hsC : G.IsClique (A : Set V)) (htC : G.IsClique (B : Set V))
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (m : ℕ) (hD : p.length=m+2)
    (hU : (A∪corridorInterior p)∪B=univ) (hcov : G=corridorSupportGraph A B p) :
    ∃ e : corridorJoinedGraph A B ⟨s,hs⟩ ⟨t,ht⟩ m ≃g G,
      (∀ i,e i=corridorLabel A B p m i) ∧
      ∀ i j,randomTarget (corridorJoined A B ⟨s,hs⟩ ⟨t,ht⟩ m) i=randomTarget (ofGraph G hG) j := by
  classical
  let U := (A∪corridorInterior p)∪B
  let J := corridorJoined A B ⟨s,hs⟩ ⟨t,ht⟩ m
  let L := (A⊕Fin (m+1))⊕B
  let : Nontrivial L := ⟨⟨.inl (.inl ⟨s,hs⟩),.inr ⟨t,ht⟩,by simp⟩⟩
  obtain ⟨old,_,hold,_,_⟩ := corridor_label_bijections A B p hs ht hmin m hD
  have sur : Function.Surjective (Subtype.val : U→V) := by
    intro x
    exact ⟨⟨x,by change x∈(A∪corridorInterior p)∪B;rw [hU];exact mem_univ _⟩,rfl⟩
  let e := old.trans (Equiv.ofBijective (Subtype.val : U→V) ⟨Subtype.val_injective,sur⟩)
  have points (i) : e i=corridorLabel A B p m i := hold i
  have cs (i j) : J.c i j=if G.Adj (e i) (e j) then 1 else 0 := by
    rw [points,points]
    have he := corridor_joined_conductance A B p hs ht hsC htC hmin m hD i j
    by_cases h : G.Adj (corridorLabel A B p m i) (corridorLabel A B p m j)
    · have h' : (corridorSupportGraph A B p).Adj _ _ := hcov.le h
      simpa only [ite_eq_left h,ite_eq_left h'] using he
    · have h' : ¬(corridorSupportGraph A B p).Adj _ _ := fun hh ↦ h ((corridorSupportGraph_le A B p) hh)
      simpa only [ite_eq_right h,ite_eq_right h'] using he
  let iso : corridorJoinedGraph A B ⟨s,hs⟩ ⟨t,ht⟩ m ≃g G := {
    __ := e
    map_rel_iff' := by
      intro i j
      change G.Adj (e i) (e j) ↔ i≠j ∧ 0<J.c i j
      rw [cs]
      by_cases h : G.Adj (e i) (e j)
      · have d : i≠j := fun eq ↦ h.ne (congrArg e eq)
        simp [h,d]
      · simp [h] }
  exact ⟨iso,points,randomTarget_equiv_conductance J (ofGraph G hG) e cs⟩

omit [Fintype V] in
/-- Transferring the actual clique vertex types to the original paper's
Fin-cardinal barbell, preserving the designated ports (not a cardinality-
only equality). The target is definitionally `positiveBarbell a b m`. -/
theorem corridor_joined_standard_labels (A B : Finset V) (s : A) (t : B) (a b m : ℕ)
    (ha : A.card=a+1) (hb : B.card=b+1) :
    let J := insertMiddle (completeNetwork (Fin (a+1))) (completeNetwork (Fin (b+1)))
      (corridorMiddle m) 0 0 0 (Fin.last m)
    ∃ e : ((A⊕Fin (m+1))⊕B) ≃ ((Fin (a+1)⊕Fin (m+1))⊕Fin (b+1)),
      e (.inl (.inl s))=.inl (.inl 0) ∧ e (.inr t)=.inr 0 ∧
      (∀ j,e (.inl (.inr j))=.inl (.inr j)) ∧
      ∀ i j,(corridorJoined A B s t m).c i j=J.c (e i) (e j) := by
  classical
  let ea₀ := Finset.equivFinOfCardEq (s:=A) ha
  let eb₀ := Finset.equivFinOfCardEq (s:=B) hb
  let ea := ea₀.trans (Equiv.swap (ea₀ s) 0)
  let eb := eb₀.trans (Equiv.swap (eb₀ t) 0)
  have ea0 : ea s=0 := by simp [ea]
  have eb0 : eb t=0 := by simp [eb]
  have ea_iff (i) : ea i=0 ↔ i=s := by rw [←ea0,ea.injective.eq_iff]
  have eb_iff (i) : eb i=0 ↔ i=t := by rw [←eb0,eb.injective.eq_iff]
  let e := (ea.sumCongr (Equiv.refl (Fin (m+1)))).sumCongr eb
  refine ⟨e,by simp [e,ea0],by simp [e,eb0],fun _ ↦ rfl,?_⟩
  have comp {q : ℕ} (i j : Fin (q+1)) : (completeNetwork (Fin (q+1))).c i j=
      if i≠j then 1 else 0 := rfl
  rintro ((i|i)|i) ((j|j)|j) <;>
    simp [corridorJoined,insertMiddle,e,joinLL,joinRR,joinLR,joinRL,occupiedClique_c,comp,ea_iff,eb_iff]

/-- The nonspanning case in the literal input type of
`exists_winning_simple_corridor`: m+1 middle vertices, r+1 omitted labels.
Only the omitted vertices are enumerated arbitrarily; every old graph label
and every old conductance are unchanged. -/
theorem actual_first_edge_finite_omissions [DecidableRel G.Adj] (A B : Finset V) (p : G.Walk s t)
    (hs : s∈A) (ht : t∈B) (hsC : G.IsClique (A : Set V)) (htC : G.IsClique (B : Set V))
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (m r : ℕ) (hD : p.length=m+2)
    (hr : ((A∪corridorInterior p)∪B)ᶜ.card=r+1) :
    let L := A⊕(Fin (m+1)⊕B)
    let J := unitJoin (occupiedClique A ⟨s,hs⟩)
      (unitJoin (corridorMiddle m) (occupiedClique B ⟨t,ht⟩) (Fin.last m) ⟨t,ht⟩)
      ⟨s,hs⟩ (.inl 0)
    ∃ e : (L⊕Fin (r+1))≃V,
      (∀ i j,J.c i j=if (corridorSupportGraph A B p).Adj (e (.inl i)) (e (.inl j)) then 1 else 0) ∧
      ∀ i j, J.c i j ≤ (if (G.comap e).Adj (.inl i) (.inl j) then 1 else 0) := by
  classical
  let U := (A∪corridorInterior p)∪B
  obtain ⟨e,_,hcore,hG⟩ := actual_first_edge_retyping A B p hs ht hsC htC hmin m hD
  have card : Fintype.card {v : V // v∉U}=r+1 := by
    rw [Fintype.card_subtype_compl (fun v : V ↦ v∈U),Fintype.card_coe]
    exact (Finset.card_compl U).symm.trans hr
  let f := ((Equiv.refl _).sumCongr (Fintype.equivFinOfCardEq card).symm).trans e
  exact ⟨f,hcore,hG⟩

#print axioms actual_first_edge_finite_omissions
#print axioms corridor_label_bijections
#print axioms corridor_core_adjacencies
#print axioms first_bridge_rebracket
#print axioms corridor_joined_conductance
#print axioms actual_first_edge_retyping
#print axioms actual_spanning_barbell_isomorphism
#print axioms corridor_joined_standard_labels
end KiwiLean.S0007
