# S0007: exact eventual Kemeny maximizer and stability

**Current check boundary:** the actual arbitrary maximizing graph's bare barbell shape is strictly proved; exact-parameter recertification and the terminal all-maximizer equivalence are in progress. The two-way unrestricted asymptotic stability and edit companion are also in progress. Do not mark the entire ranking entry green until all endpoint checks below pass.

## Exact eventual theorem

For a finite vertex type V and any actual starting vertex, maximize the simple-random-walk mean hitting time to an independent stationarity-distributed target over connected simple graphs on V. The formalized route proves for n=|V|≥10^40 every maximizing graph is a bare barbell; it does not assert this for smaller orders. The explicit cutoff is deliberately very coarse, not optimal. The exact two equal clique sizes are floor((n+1)/3), and the joining path has n−2 floor((n+1)/3)+1 edges. Finite attainment and actual graph isomorphism yield a single canonical extremizer, up to relabeling, and hence the exact iff for every candidate graph.

- Actual graph construction, heavy-component quotient spanning tree, best cut and two real dense cells, actual shortest path and omitted count.
- Edge forcing and canonical sealed cliques use the strict electrical edge-improvement formula in the original maximizing graph.
- Both switching comparisons build a true connected simple graph on the same vertex type. The scalar margins follow from actual degree mass, the original path and the actual omissions; no favorable margin is postulated.
- The balanced bare-barbell formula and finite integer comparison determine the exact sizes; the canonical graph is a literal SimpleGraph, not just equal cardinalities or an objective polynomial.

The current strict shape endpoint is KiwiLean.S0007.sealed_corridor_spanning_bare; the intended final exact theorem file is KiwiLean/S0007/ExactMaximizer.lean. See the separate completed-per-module receipts.

## Other ranked manuscripts (do not omit)

- The attained maximum over connected simple graphs on Fin n has the Aldous–Fill asymptotic n³/54 + O(n^(5/2)), using the actual graph threshold estimate and same-order balanced comparator.
- Full sequence stability: for arbitrary varying finite vertex types with n→∞, the true normalized Kemeny constant tends to 1/54 if and only if there are disjoint actual vertex sets with normalized sizes and set distance tending to 1/3 and counts of missing unordered clique edges o(n²). The equivalent ordered lost-slot condition counts self-pairs too, which changes the defect by only O(n). This condition is not mere edit closeness (shortcuts matter).
- The geometric edit addendum uses an actual shortest connecting path, deletes o(n) omitted vertices, fills o(n²) missing clique edges, and deletes O(n) extraneous terminal attachment edges. The retained graph is an actual barbell up to isomorphism, with all three sizes/lengths asymptotic to n/3.

Only mark the whole row when the final exact, asymptotic and both stability directions plus edit conclusions are strictly checked together against the pinned source closure.

## Stability edit source (pending strict pass)

````lean
import KiwiLean.S0007.CorridorActualIsometry
import KiwiLean.S0007.StabilityConditions
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.Asymptotics.Basic

/-! Deleting the exceptional vertices of an almost-clique corridor and
editing only the two ends yields a literal two-clique-plus-simple-path
graph. We count *ordered* edits; this is also an upper bound on the number
of unordered simple-edge edits. No completeness or density is assumed. -/
namespace KiwiLean.S0007
noncomputable section
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The actual target graph: complete all distinct pairs within either
end, and include precisely the consecutive edges of the specified walk.
Vertices outside the two ends and the path are isolated. -/
def editedBareCorridor {G : SimpleGraph V} (A B : Finset V) {s t : V} (p : G.Walk s t) : SimpleGraph V where
  Adj x y := (x≠y ∧ ((x∈A ∧ y∈A) ∨ (x∈B ∧ y∈B))) ∨
    ∃ i<p.length,(x=p.getVert i ∧ y=p.getVert (i+1)) ∨ (y=p.getVert i ∧ x=p.getVert (i+1))
  symm := ⟨by
    intro x y he
    rcases he with ⟨hn,h|h⟩|⟨i,hi,h⟩
    · exact Or.inl ⟨hn.symm,Or.inl h.symm⟩
    · exact Or.inl ⟨hn.symm,Or.inr h.symm⟩
    · exact Or.inr ⟨i,hi,h.symm⟩⟩
  loopless := ⟨by
    intro x h
    rcases h with ⟨hn,_⟩|⟨i,hi,h|h⟩
    · exact hn rfl
    · exact (p.adj_getVert_succ hi).ne (h.1.symm.trans h.2)
    · exact (p.adj_getVert_succ hi).ne (h.1.symm.trans h.2)⟩

private def fillPairs (G : SimpleGraph V) (S : Finset V) : Finset (V×V) :=
  S.biUnion fun x ↦ ((S.filter fun y ↦ ¬G.Adj x y).erase x).image (Prod.mk x)

omit [Fintype V] in
private lemma mem_fillPairs (G : SimpleGraph V) (S : Finset V) (x y : V) :
    (x,y)∈fillPairs G S ↔ x≠y ∧ ¬G.Adj x y ∧ x∈S ∧ y∈S := by
  simp only [fillPairs,mem_biUnion,mem_image,mem_erase,mem_filter,Prod.mk.injEq]
  constructor
  · rintro ⟨i,hi,j,⟨hj,hj',hn⟩,rfl,rfl⟩
    exact ⟨hj.symm,hn,hi,hj'⟩
  · rintro ⟨hne,hn,h₁,h₂⟩;exact ⟨x,h₁,y,⟨hne.symm,h₂,hn⟩,rfl,rfl⟩

omit [Fintype V] in
private lemma fillPairs_card (G : SimpleGraph V) (S : Finset V) :
    (fillPairs G S).card≤∑ x∈S,(S.filter (fun y ↦ ¬G.Adj x y)).card := by
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro x _
  exact card_image_le.trans (card_le_card (erase_subset _ _))

/-- Literal graph edits on the retained vertices. `O`, `add`, `del`
are actual finite labeled sets, not bounds on a hypothetical edit. -/
def IsCorridorEdit (G : SimpleGraph V) (A B : Finset V) (D : ℕ)
    (O : Finset V) (add del : Finset (V×V)) : Prop :=
  ∃ s∈A,∃ t∈B,∃ p : G.Walk s t,p.length=D ∧ p.IsPath ∧
    (∀ a∈A,∀ b∈B,p.length≤G.dist a b) ∧ Disjoint A B ∧ Disjoint (A∪B) (corridorInterior p) ∧
    O=((A∪B)∪corridorInterior p)ᶜ ∧
    (∀ x y,(x,y)∈add ↔ x≠y ∧ ¬G.Adj x y ∧ ((x∈A ∧ y∈A) ∨ (x∈B ∧ y∈B))) ∧
    (∀ x y,(x,y)∈del → G.Adj x y ∧
      ((x∈A ∧ y=p.getVert 1) ∨ (x∈B ∧ y=p.getVert (D-1)) ∨
       (y∈A ∧ x=p.getVert 1) ∨ (y∈B ∧ x=p.getVert (D-1)))) ∧
    ∀ x∉O,∀ y∉O,(editedBareCorridor A B p).Adj x y ↔
      (G.Adj x y ∧ (x,y)∉del) ∨ (x,y)∈add

/-- Endpoints, path and distance are arbitrary except that the path is a
shortest connector. Filling costs no more than the two actual lost-slot
counts. Pruning off-path attachments costs at most 2n *ordered* edges,
independently of the density defects or the number of omitted vertices. -/
theorem finite_geodesic_barbell_edits (G : SimpleGraph V) (A B : Finset V) {s t : V}
    (p : G.Walk s t) (hs : s∈A) (ht : t∈B) (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b)
    (hD : 3≤p.length) :
    ∃ (O : Finset V) (add del : Finset (V×V)), IsCorridorEdit G A B p.length O add del ∧
      O.card+A.card+B.card+(p.length-1)=Fintype.card V ∧
      add.card≤(∑x∈A,(A.filter fun y ↦ ¬G.Adj x y).card)+(∑x∈B,(B.filter fun y ↦ ¬G.Adj x y).card) ∧
      del.card≤2*Fintype.card V := by
  classical
  let H := corridorSupportGraph A B p
  let U := (A∪B)∪corridorInterior p
  let O := Uᶜ
  let l := p.getVert 1
  let r := p.getVert (p.length-1)
  let C := ((A×ˢ{l})∪(B×ˢ{r}))∪(({l}×ˢA)∪({r}×ˢB))
  let del := C.filter fun ij ↦ G.Adj ij.1 ij.2 ∧ ¬H.Adj ij.1 ij.2
  let add := fillPairs G A∪fillPairs G B
  have split := actual_corridor_partition A B p hs ht hmin (by omega)
  have cm (x y : V) : (x,y)∈C ↔
      ((x∈A ∧ y=l) ∨ (x∈B ∧ y=r) ∨ (y∈A ∧ x=l) ∨ (y∈B ∧ x=r)) := by
    simp only [C,mem_union,mem_product,mem_singleton]; tauto
  have cmem (x y : V) (he : (x,y)∈del) := (mem_filter.mp he : (x,y)∈C ∧ G.Adj x y ∧ ¬H.Adj x y)
  have addmem (x y : V) : (x,y)∈add ↔ x≠y ∧ ¬G.Adj x y ∧ ((x∈A ∧ y∈A) ∨ (x∈B ∧ y∈B)) := by
    simp only [add,mem_union,mem_fillPairs]; tauto
  have old (x) (hx : x∈U) (y) (hy : y∈U) : H.Adj x y ↔ G.Adj x y ∧ (x,y)∉del := by
    constructor
    · exact fun h ↦ ⟨h.1,fun hz ↦ (cmem x y hz).2.2 h⟩
    · rintro ⟨hg,hd⟩
      by_contra hn
      have hit := actual_extra_contacts A B p hs ht hmin hD hx hy (show (corridorResidual G H).Adj x y from ⟨hg,hn⟩)
      exact hd (mem_filter.mpr ⟨(cm x y).mpr hit,hg,hn⟩)
  have ch : del.card≤2*Fintype.card V := by
    have c := calc
      del.card ≤ C.card := card_filter_le ..
      _ ≤ ((A×ˢ{l})∪(B×ˢ{r})).card+(({l}×ˢA)∪({r}×ˢB)).card := card_union_le ..
      _ ≤ (A×ˢ{l}).card+(B×ˢ{r}).card+(({l}×ˢA).card+({r}×ˢB).card) :=
        Nat.add_le_add (card_union_le ..) (card_union_le ..)
    simp only [card_product,card_singleton,mul_one,one_mul] at c
    have hab := Finset.card_union_of_disjoint split.1
    have un := (A∪B).card_le_univ
    omega
  refine ⟨O,add,del,?_,split.2.2.2,(card_union_le ..).trans
    (Nat.add_le_add (fillPairs_card G A) (fillPairs_card G B)),ch⟩
  refine ⟨s,hs,t,ht,p,rfl,p.isPath_of_length_eq_dist (le_antisymm (hmin s hs t ht) (G.dist_le p)),
    hmin,split.1,split.2.1,rfl,addmem,fun x y h ↦ ⟨(cmem x y h).2.1,(cm x y).mp (cmem x y h).1⟩,?_⟩
  intro x hx y hy
  have hxu : x∈U := by simpa [O] using hx
  have hyu : y∈U := by simpa [O] using hy
  rw [←old x hxu y hyu,addmem]
  constructor
  · rintro (⟨ne,hc⟩|⟨i,hi,h|h⟩)
    · by_cases hg : G.Adj x y
      · exact Or.inl ⟨hg,hc.elim Or.inl (fun h ↦ Or.inr (Or.inl h))⟩
      · exact Or.inr ⟨ne,hg,hc⟩
    · rcases h with ⟨rfl,rfl⟩
      exact Or.inl ⟨p.adj_getVert_succ hi,Or.inr (Or.inr ⟨i,hi,Or.inl ⟨rfl,rfl⟩⟩)⟩
    · rcases h with ⟨rfl,rfl⟩
      exact Or.inl ⟨(p.adj_getVert_succ hi).symm,Or.inr (Or.inr ⟨i,hi,Or.inr ⟨rfl,rfl⟩⟩)⟩
  · rintro (⟨hg,h|h|step⟩|⟨ne,_,hc⟩)
    · exact Or.inl ⟨hg.ne,Or.inl h⟩
    · exact Or.inl ⟨hg.ne,Or.inr h⟩
    · exact Or.inr step
    · exact Or.inl ⟨ne,hc⟩

/-- The actual undirected simple edges represented by a labeled set of directed edits. -/
def undirectedEdits (F : Finset (V×V)) : Finset (Sym2 V) := F.image (fun z ↦ Sym2.mk z.1 z.2)

/-- The edit budget holds for literal unordered edges too. -/
theorem finite_geodesic_undirected_edit_budget (G : SimpleGraph V) (A B : Finset V) {s t : V}
    (p : G.Walk s t) (hs : s∈A) (ht : t∈B) (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b)
    (hD : 3≤p.length) :
    ∃ (O : Finset V) (add del : Finset (V×V)), IsCorridorEdit G A B p.length O add del ∧
      (undirectedEdits add).card≤lostSlots G A+lostSlots G B ∧
      (undirectedEdits del).card≤2*Fintype.card V := by
  obtain ⟨O,add,del,h,_,cap,d⟩ := finite_geodesic_barbell_edits G A B p hs ht hmin hD
  exact ⟨O,add,del,h,card_image_le.trans cap,card_image_le.trans d⟩

#print axioms finite_geodesic_barbell_edits
end
end KiwiLean.S0007


/-! The retained graph after editing is isomorphic, on the actual old
vertex labels, to the complete-network/path barbell. The original two
sets need not be cliques. -/
namespace KiwiLean.S0007
noncomputable section
open Finset Electrical
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s t : V}

omit [Fintype V] [DecidableEq V] in
private lemma complete_or_old (A B : Finset V) (p : G.Walk s t) (x y : V) :
    (editedBareCorridor A B p).Adj x y ↔ (corridorSupportGraph A B p).Adj x y ∨
      (x≠y ∧ ((x∈A ∧ y∈A) ∨ (x∈B ∧ y∈B))) := by
  constructor
  · rintro (hc|⟨j,hj,h|h⟩)
    · exact Or.inr hc
    · rcases h with ⟨rfl,rfl⟩
      exact Or.inl ⟨p.adj_getVert_succ hj,Or.inr (Or.inr ⟨j,hj,Or.inl ⟨rfl,rfl⟩⟩)⟩
    · rcases h with ⟨rfl,rfl⟩
      exact Or.inl ⟨(p.adj_getVert_succ hj).symm,Or.inr (Or.inr ⟨j,hj,Or.inr ⟨rfl,rfl⟩⟩)⟩
  · rintro (⟨hg,h|h|step⟩|h)
    · exact Or.inl ⟨hg.ne,Or.inl h⟩
    · exact Or.inl ⟨hg.ne,Or.inr h⟩
    · exact Or.inr step
    · exact Or.inl h

/-- The bijection sends every path label to the corresponding original
path vertex and keeps each clique vertex fixed; after the prescribed
deletions and additions it is a graph isomorphism. -/
theorem edited_corridor_graph_iso (A B : Finset V) (p : G.Walk s t) (hs : s∈A) (ht : t∈B)
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (m : ℕ) (hD : p.length=m+2) :
    let U := (A∪corridorInterior p)∪B
    ∃ e : corridorJoinedGraph A B ⟨s,hs⟩ ⟨t,ht⟩ m ≃g (editedBareCorridor A B p).induce ↑U,
      ∀ i,(e i : V)=corridorLabel A B p m i := by
  classical
  let E := editedBareCorridor A B p
  let H := corridorSupportGraph A B p
  let P (i : Fin (m+1)) := p.getVert (i.val+1)
  let U := (A∪corridorInterior p)∪B
  let J := corridorJoined A B ⟨s,hs⟩ ⟨t,ht⟩ m
  obtain ⟨old,_,labs,_,_⟩ := corridor_label_bijections A B p hs ht hmin m hD
  obtain ⟨ab,hi,_,_⟩ := actual_corridor_partition A B p hs ht hmin (by omega)
  obtain ⟨noAB,al,br,md⟩ := corridor_core_adjacencies A B p hs ht hmin m hD
  have mi (i : Fin (m+1)) : P i∈corridorInterior p :=
    (mem_corridorInterior p _).mpr ⟨i.val+1,by omega,by have := i.isLt; omega,rfl⟩
  have na (i : Fin (m+1)) : P i∉A := fun h ↦ disjoint_left.mp hi (mem_union_left _ h) (mi i)
  have nb (i : Fin (m+1)) : P i∉B := fun h ↦ disjoint_left.mp hi (mem_union_right _ h) (mi i)
  have alter (x y : V) (hn : ¬((x∈A ∧ y∈A) ∨ (x∈B ∧ y∈B))) : E.Adj x y ↔ H.Adj x y := by
    rw [complete_or_old]; tauto
  have ap (i : A) (j : Fin (m+1)) : E.Adj i (P j) ↔ i=⟨s,hs⟩ ∧ j=0 := by
    rw [alter _ _ (by simp [na j,nb j])];simpa only [Subtype.ext_iff] using al i i.property j
  have pb (i : Fin (m+1)) (j : B) : E.Adj (P i) j ↔ i=Fin.last m ∧ j=⟨t,ht⟩ := by
    rw [alter _ _ (by simp [na i,nb i])];simpa only [Subtype.ext_iff] using br j j.property i
  have deny (i : A) (j : B) : ¬E.Adj i j := by
    have notA : (j:V)∉A := fun h ↦ disjoint_left.mp ab h j.property
    have notB : (i:V)∉B := disjoint_left.mp ab i.property
    rw [alter _ _ (fun h ↦ h.elim (fun t ↦ notA t.2) (fun t ↦ notB t.1))]
    exact noAB i i.property j j.property
  have os (i j : Fin (m+1)) : E.Adj (P i) (P j) ↔ (SimpleGraph.pathGraph (m+1)).Adj i j := by
    rw [alter _ _ (by simp [na i,nb i])]; exact md i j
  have left (i j : A) : E.Adj i j ↔ i≠j :=
    ⟨fun h eq ↦ h.ne (congrArg Subtype.val eq),fun h ↦ Or.inl ⟨fun he ↦ h (Subtype.ext he),Or.inl ⟨i.property,j.property⟩⟩⟩
  have right (i j : B) : E.Adj i j ↔ i≠j :=
    ⟨fun h eq ↦ h.ne (congrArg Subtype.val eq),fun h ↦ Or.inl ⟨fun he ↦ h (Subtype.ext he),Or.inr ⟨i.property,j.property⟩⟩⟩
  have ind (P Q : Prop) [Decidable P] [Decidable Q] (e : P↔Q) :
      (if P then (1:ℝ) else 0)=(if Q then 1 else 0) := by
    by_cases h : P
    · simp [h,e.mp h]
    · simp [h,mt e.mpr h]
  have cs (i j) : J.c i j=if E.Adj (corridorLabel A B p m i) (corridorLabel A B p m j) then (1:ℝ) else 0 := by
    rcases i with (i|i)|i <;> rcases j with (j|j)|j
    · change (if i≠j then (1:ℝ) else 0)=if E.Adj i j then 1 else 0; exact ind _ _ (left i j).symm
    · change (if i=⟨s,hs⟩ ∧ j=0 then (1:ℝ) else 0)=if E.Adj i (P j) then 1 else 0;exact ind _ _ (ap i j).symm
    · change (if (Sum.inl i : A⊕Fin (m+1))=Sum.inr (Fin.last m) ∧ j=⟨t,ht⟩ then (1:ℝ) else 0)=if E.Adj i j then 1 else 0
      exact ind _ _ ⟨fun z ↦ nomatch z.1,fun h ↦ (deny i j h).elim⟩
    · change (if i=0 ∧ j=⟨s,hs⟩ then (1:ℝ) else 0)=if E.Adj (P i) j then 1 else 0
      exact ind _ _ ((E.adj_comm.trans (ap j i)).trans and_comm).symm
    · change (if (SimpleGraph.pathGraph (m+1)).Adj i j then (1:ℝ) else 0)=if E.Adj (P i) (P j) then 1 else 0;exact ind _ _ (os i j).symm
    · change (if (Sum.inr i : A⊕Fin (m+1))=Sum.inr (Fin.last m) ∧ j=⟨t,ht⟩ then (1:ℝ) else 0)=if E.Adj (P i) j then 1 else 0
      exact ind _ _ (by simpa only [Sum.inr.injEq] using (pb i j).symm)
    · change (if i=⟨t,ht⟩ ∧ (Sum.inl j : A⊕Fin (m+1))=Sum.inr (Fin.last m) then (1:ℝ) else 0)=if E.Adj i j then 1 else 0
      exact ind _ _ ⟨fun z ↦ nomatch z.2,fun h ↦ (deny j i (E.symm h)).elim⟩
    · change (if i=⟨t,ht⟩ ∧ (Sum.inr j : A⊕Fin (m+1))=Sum.inr (Fin.last m) then (1:ℝ) else 0)=if E.Adj i (P j) then 1 else 0
      exact ind _ _ (by simpa only [Sum.inr.injEq] using ((E.adj_comm.trans (pb j i)).trans and_comm).symm)
    · change (if i≠j then (1:ℝ) else 0)=if E.Adj i j then 1 else 0;exact ind _ _ (right i j).symm
  let iso : corridorJoinedGraph A B ⟨s,hs⟩ ⟨t,ht⟩ m ≃g E.induce (↑U : Set V) := {
    __ := old
    map_rel_iff' := by
      intro i j
      change E.Adj (old i : V) (old j : V) ↔ i≠j ∧ 0<J.c i j
      rw [labs,labs,cs]
      by_cases h : E.Adj (corridorLabel A B p m i) (corridorLabel A B p m j)
      · simpa only [ite_eq_left h,zero_lt_one,and_true] using
          (iff_of_true h (fun eq ↦ h.ne (congrArg (corridorLabel A B p m) eq)))
      · simp [h] }
  exact ⟨iso,labs⟩

#print axioms edited_corridor_graph_iso
end
end KiwiLean.S0007


/-! The edit addendum of the full asymptotic stability theorem. Here the
sequence may approach the maximum at any rate; the proof uses only the
literal structural condition, not exact or quantitatively near maximality. -/
namespace KiwiLean.S0007
noncomputable section
open Filter Finset Asymptotics
open scoped Classical Topology
universe u

/-- The deletion and additions produce an actual barbell after deleting O;
the isomorphism uses exactly the same geodesic as these edit sets. -/
def HasBareEditIso {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) (D : ℕ) (O : Finset V) (add del : Finset (V×V)) : Prop :=
  ∃ (s : V) (hs : s∈A) (t : V) (ht : t∈B) (p : G.Walk s t) (m : ℕ),p.length=D ∧ D=m+2 ∧ p.IsPath ∧
      let U := (A∪corridorInterior p)∪B
      O=Uᶜ ∧ (∀ x∉O,∀ y∉O,(editedBareCorridor A B p).Adj x y ↔
        (G.Adj x y ∧ (x,y)∉del) ∨ (x,y)∈add) ∧
      ∃ e : corridorJoinedGraph A B ⟨s,hs⟩ ⟨t,ht⟩ m ≃g (editedBareCorridor A B p).induce ↑U,
        ∀ i,(e i : V)=corridorLabel A B p m i

private lemma iso_of_corridor_edit {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B O : Finset V} {D : ℕ} {add del : Finset (V×V)} (hD : 3≤D)
    (h : IsCorridorEdit G A B D O add del) : HasBareEditIso G A B D O add del := by
  obtain ⟨s,hs,t,ht,p,hp,path,hmin,_,_,eo,_,_,edit⟩ := h
  let m := D-2
  have hm : D=m+2 := by dsimp [m];omega
  obtain ⟨e,he⟩ := edited_corridor_graph_iso A B p hs ht hmin m (hp.trans hm)
  have sets : (A∪B)∪corridorInterior p=(A∪corridorInterior p)∪B := by ext v;simp only [mem_union];tauto
  rw [sets] at eo
  exact ⟨s,hs,t,ht,p,m,hp,hm,path,eo,edit,e,he⟩

/-- Delete o(N) actual vertices, add o(N²) actual missing ordered edges,
and delete O(N) actual terminal-attachment ordered edges. The edited
induced graph is isomorphic to the true joined barbell, with every label
on the specified physical path. -/
theorem near_clique_pair_edit_to_barbell {V : ℕ→Type u} [∀ i,Fintype (V i)] [∀ i,DecidableEq (V i)]
    (G : (i : ℕ)→SimpleGraph (V i)) (conn : ∀ i,(G i).Connected)
    (hn : Tendsto (fun i ↦ Fintype.card (V i)) atTop atTop) (pair : NearCliquePair G) :
    ∃ (O : (i : ℕ)→Finset (V i)) (add del : (i : ℕ)→Finset (V i×V i)),
      Tendsto (fun i ↦ ((O i).card:ℝ)/(Fintype.card (V i):ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun i ↦ ((add i).card:ℝ)/(Fintype.card (V i):ℝ)^2) atTop (𝓝 0) ∧
      (fun i ↦ ((del i).card:ℝ)) =O[atTop] (fun i ↦ (Fintype.card (V i):ℝ)) ∧
      ∀ᶠ i in atTop, IsCorridorEdit (G i) (pair.left i) (pair.right i) (pair.sep i) (O i) (add i) (del i) ∧
        HasBareEditIso (G i) (pair.left i) (pair.right i) (pair.sep i) (O i) (add i) (del i) := by
  classical
  let N (i : ℕ) : ℝ := Fintype.card (V i)
  let Good i := 3≤pair.sep i ∧ IsSetDistance (G i) (pair.left i) (pair.right i) (pair.sep i)
  have big : ∀ᶠ i in atTop,18≤Fintype.card (V i) := hn.eventually_ge_atTop _
  have near := pair.distance.eventually (Ioi_mem_nhds (show (1/6:ℝ)<1/3 by norm_num))
  have good : ∀ᶠ i in atTop, Good i := by
    filter_upwards [big,near,pair.geometry] with i hi hd hc
    refine ⟨?_,hc.2⟩
    have hp : (0:ℝ)<Fintype.card (V i) := by exact_mod_cast (show 0<Fintype.card (V i) by omega)
    have hx := (lt_div_iff₀ hp).mp hd
    exact_mod_cast (show (3:ℝ)≤pair.sep i by linarith only [hx,show (18:ℝ)≤Fintype.card (V i) by exact_mod_cast hi])
  have parts (i) : ∃ (O : Finset (V i)) (add del : Finset (V i×V i)), Good i →
      IsCorridorEdit (G i) (pair.left i) (pair.right i) (pair.sep i) O add del ∧
      O.card+(pair.left i).card+(pair.right i).card+(pair.sep i-1)=Fintype.card (V i) ∧
      add.card≤lostSlots (G i) (pair.left i)+lostSlots (G i) (pair.right i) ∧ del.card≤2*Fintype.card (V i) := by
    by_cases h : Good i
    · obtain ⟨s,hs,t,ht,hd⟩ := h.2.1
      obtain ⟨p,_,hp⟩ := (conn i).exists_path_of_dist s t
      have he : p.length=pair.sep i := hp.trans hd.symm
      obtain ⟨O,add,del,z⟩ := finite_geodesic_barbell_edits (G i) (pair.left i) (pair.right i) p hs ht
        (fun a ha b hb ↦ by rw [he];exact h.2.2 a ha b hb) (by rw [he];exact h.1)
      rw [he] at z
      exact ⟨O,add,del,fun _ ↦ z⟩
    · exact ⟨∅,∅,∅,fun he ↦ (h he).elim⟩
  choose O add del hparts using parts
  refine ⟨O,add,del,?_,?_,?_,?_⟩
  · have nr : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.comp hn
    have inv : Tendsto (fun i ↦ (1:ℝ)/N i) atTop (𝓝 0) := by simpa only [one_div] using tendsto_inv_atTop_zero.comp nr
    have r := ((((tendsto_const_nhds (x:=(1:ℝ))).add inv).sub pair.leftSize).sub pair.rightSize).sub pair.distance
    norm_num at r
    apply r.congr'
    filter_upwards [good,big] with i hi hN
    have count := (hparts i hi).2.1
    have e : (O i).card+(pair.left i).card+(pair.right i).card+pair.sep i=Fintype.card (V i)+1 := by
      have h := hi.1; omega
    have e' : ((O i).card:ℝ)+(pair.left i).card+(pair.right i).card+pair.sep i=N i+1 := by dsimp [N];exact_mod_cast e
    have pos : N i≠0 := by dsimp [N];exact_mod_cast (show Fintype.card (V i)≠0 by omega)
    change 1+1/N i-((pair.left i).card:ℝ)/N i-((pair.right i).card:ℝ)/N i-(pair.sep i:ℝ)/N i=((O i).card:ℝ)/N i
    field_simp [pos];linarith only [e']
  · apply squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
    · filter_upwards [good] with i hi
      have cap : ((add i).card:ℝ)≤(lostSlots (G i) (pair.left i):ℝ)+lostSlots (G i) (pair.right i) := by exact_mod_cast (hparts i hi).2.2.1
      exact (div_le_div_of_nonneg_right cap (sq_nonneg _)).trans_eq (add_div ..)
    · simpa only [zero_add] using pair.leftMissing.add pair.rightMissing
  · refine isBigO_iff.mpr ⟨2,?_⟩
    filter_upwards [good] with i hi
    have left : 0≤((del i).card:ℝ) := Nat.cast_nonneg _
    have right : 0≤(Fintype.card (V i):ℝ) := Nat.cast_nonneg _
    simpa only [Real.norm_eq_abs,abs_of_nonneg left,abs_of_nonneg right] using
      (show ((del i).card:ℝ)≤2*(Fintype.card (V i):ℝ) by exact_mod_cast (hparts i hi).2.2.2)
  · filter_upwards [good] with i hi
    exact ⟨(hparts i hi).1,iso_of_corridor_edit hi.1 (hparts i hi).1⟩

#print axioms near_clique_pair_edit_to_barbell
end
end KiwiLean.S0007

````
