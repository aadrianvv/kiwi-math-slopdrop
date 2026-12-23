import KiwiLean.R412.SearchForestIndexedRead
import KiwiLean.R412.SearchForestOwnerOrder

/-! Indexed retrieval from the produced instance, with no supplied table
lookup or successful-guess predicate. All three ordinals are the literal
stock-shape, stock-owner and chronological tree indices used by the search. -/
set_option autoImplicit false
open SimpleGraph
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
open Stretch.Cone.Run Stretch
theorem actual_deck_lookup {h:ℕ} {X:Type} [Fintype X] [DecidableEq X] (b:Shape h)
    (rows:List ((X×X)×Bool)) (xs:List X) (o:X) (G:SimpleGraph X) (c:b.Clues X) (i j k:ℕ)
    (hi:(Executable.stock h).shape[i]?=some b)
    (hj:(words o xs ((Executable.stock h).nodes b))[j]?=some c.1)
    (hk:k<Fintype.card (b.Points (X:=X))^2) (hv:∀x,x∈xs) (hx:xs.Nodup)
    (hr:rows.length≤Fintype.card X^2) (H:Represents (edgeVal (rowEdge rows)) G) (hg:G.Connected) (hn:2≤Fintype.card X) :
    let d:=compileForestDeck h rows xs o
    let a:=lookupForest d.1 i j k
    let ts:=Shape.PreparedRow.rowRecords (b:=b) (c:=c) (g:=edgeVal (rowEdge rows)) (xs:=xs) o
    ∃p, (writtenWords xs ((Executable.stock h).nodes b)).1[j]?=some p ∧ pegFun o p=c.1 ∧ a.1=some ⟨b,(p,member ts k)⟩ ∧
        a.2≤lookupToll i j k (Fintype.card b.Nodes) (treeCap (Fintype.card (b.Points (X:=X)))) := by
  let S:=Executable.stock h; let ks:=S.nodes b; let W:=(writtenWords xs ks).1
  let m:=Fintype.card (b.Points (X:=X))
  let a:=(compileShapeForests b rows xs o).1; let d:=(compileForestDeck h rows xs o).1
  let ts:=Shape.PreparedRow.rowRecords (b:=b) (c:=c) (g:=edgeVal (rowEdge rows)) (xs:=xs) o
  have shape:d[i]?=some ⟨b,a⟩ := by
    change (compileForestDeck h rows xs o).1[i]?=_
    rw [streamed_shape_forest_rows,List.getElem?_map,hi];rfl
  have wordsAt: (W[j]?).map (pegFun o)=some c.1 := by
    rw [←List.getElem?_map]; change ((writtenWords xs ks).1.map (pegFun o))[j]?=_
    rw [writtenWords_read]; exact hj
  cases ep:W[j]? with
  | none => rw [ep] at wordsAt; contradiction
  | some p =>
    have pe:pegFun o p=c.1 := by simpa only [ep,Option.map_some,Option.some.injEq] using wordsAt
    obtain ⟨hj',ej⟩:=List.getElem?_eq_some_iff.mp ep
    have pin:p∈W := ej ▸ List.getElem_mem (l:=W) hj'
    obtain ⟨_,hown⟩:=compiled_owner_words h
    have pl:p.length=Fintype.card b.Nodes:=(hown b o xs).2.2 p pin
    obtain ⟨_,hp⟩:=all_physical_row_forests h
    have ev: (physicalDigitalForest b rows p xs o).1=ts := by
      have root:=(hp b rows xs o G p c.2.1 c.2.2 pin hv hx hr H hg hn).1
      rw [pe] at root; exact root
    have atPeg:a[j]?=some (p,ts) := by
      change ((wholeList (fun q=>physicalDigitalForest b rows q xs o) W).1)[j]?=_
      rw [wholeList_val,List.getElem?_map,ep]; simp only [Option.map_some,ev]
    have hn':2≤m := by change 2≤Fintype.card (X⊕b.Nodes);rw [Fintype.card_sum];omega
    have F:=forest_spec (.inl o) (every_augmented b _ G H c) (b.points_complete hv) (Hair.connected G c.1 hg) hn'
    have tl:ts.length=m^2:=F.1
    have counts:(member ts k).steps≤treeCap m:=F.2.2 k hk
    have valid:k<ts.length := tl.symm ▸ hk
    have tree:ts[k]?=some (member ts k) := by unfold member;rw [List.getElem?_eq_getElem valid];rfl
    have q:=literal_indexed_lookup d i j k b a p ts (member ts k) shape atPeg tree
    refine ⟨p,rfl,pe,q.1,q.2.trans ?_⟩
    change lookupToll i j k p.length (member ts k).steps≤lookupToll i j k (Fintype.card b.Nodes) (treeCap m)
    rw [pl]; unfold lookupToll;omega
#print axioms actual_deck_lookup
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter

