import KiwiLean.R412.SearchForestDigitalRows
/-! Precompute every forest a row of the literal search can request. Seams,
directions and LP data do not change the augmented graph, so all of them may
share the computed forest for each (shape, owner-word) pair. -/
set_option autoImplicit false
open SimpleGraph
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
open Stretch.Cone.Run Stretch
variable {X J A:Type}
def wholeList (f:J→A×ℕ) : List J→List (J×A)×ℕ
  | [] => ([],1)
  | j::js => let p:=f j; let v:=wholeList f js; ((j,p.1)::v.1,p.2+v.2+4)
theorem wholeList_val (f:J→A×ℕ) (js:List J) : (wholeList f js).1=js.map (fun j=>(j,(f j).1)) := by
  induction js with
  | nil => rfl
  | cons j js ih => simp only [wholeList,List.map_cons,ih]
theorem wholeList_work (f:J→A×ℕ) (js:List J) (c:ℕ) (h:∀j∈js,(f j).2≤c) :
    (wholeList f js).2≤1+js.length*(c+4) := by
  induction js with
  | nil => simp [wholeList]
  | cons j js ih =>
    have H:=h j (List.mem_cons_self); have I:=ih (fun u hu=>h u (List.mem_cons_of_mem _ hu))
    change (f j).2+(wholeList f js).2+4≤_
    rw [List.length_cons,Nat.succ_mul js.length]; omega
variable [Fintype X] [DecidableEq X] {h:ℕ}
abbrev PegForest (b:Shape h) (X:Type) := List (b.Nodes×X) × List (Result (X⊕b.Nodes))
def compileShapeForests (b:Shape h) (rows:List ((X×X)×Bool)) (xs:List X) (o:X) :=
  let p:=writtenWords xs ((Executable.stock h).nodes b)
  let arr:=wholeList (fun q=>physicalDigitalForest b rows q xs o) p.1
  (arr.1,p.2+arr.2+3)
def sectionDeck {J:Type} {A:J→Type} (f:∀j,A j×ℕ) : List J→List (Σj,A j)×ℕ
  | [] => ([],1)
  | j::js => let p:=f j; let v:=sectionDeck f js; (⟨j,p.1⟩::v.1,p.2+v.2+4)
theorem sectionDeck_val {J:Type} {A:J→Type} (f:∀j,A j×ℕ) (js:List J) :
    (sectionDeck f js).1=js.map (fun j=>⟨j,(f j).1⟩) := by
  induction js with
  | nil => rfl
  | cons j js ih => simp only [sectionDeck,List.map_cons,ih]
theorem sectionDeck_work {J:Type} {A:J→Type} (f:∀j,A j×ℕ) (js:List J) (c:ℕ) (h:∀j,(f j).2≤c) :
    (sectionDeck f js).2≤1+js.length*(c+4) := by
  induction js with
  | nil => simp [sectionDeck]
  | cons j js ih =>
    have H:=h j; change (f j).2+(sectionDeck f js).2+4≤_
    rw [List.length_cons,Nat.succ_mul js.length]; omega
def compileForestDeck (h:ℕ) (rows:List ((X×X)×Bool)) (xs:List X) (o:X) : List (Σ b:Shape h,List (PegForest b X))×ℕ :=
  sectionDeck (fun b=>compileShapeForests b rows xs o) (Executable.stock h).shape
theorem all_shapes_cost (h:ℕ) : ∃k:ℕ,∀ {X:Type} [Fintype X] [DecidableEq X] (b:Shape h) (rows:List ((X×X)×Bool))
    (xs:List X) (o:X) (G:SimpleGraph X), (∀x,x∈xs)→xs.Nodup → rows.length≤Fintype.card X^2→
    Represents (edgeVal (rowEdge rows)) G→G.Connected→2≤Fintype.card X→
    (compileShapeForests b rows xs o).2≤(Fintype.card X+2)^k := by
  obtain ⟨K,hK⟩:=all_physical_row_forests h; obtain ⟨L,hL⟩:=compiled_owner_words h
  have n:=VisitGrowth.self (id:ℕ→ℕ); have z:=n.add (VisitGrowth.const 2)
  obtain ⟨k,hk⟩:=(z.pow L).add (((VisitGrowth.const 1).add ((z.pow (4*h)).mul ((z.pow K).add (VisitGrowth.const 4)))).add (VisitGrowth.const 3))
  refine ⟨k,?_⟩; intro X _ _ b rows xs o G hv hx hr H hg hn
  let p:=writtenWords xs ((Executable.stock h).nodes b)
  let f:=fun q=>physicalDigitalForest b rows q xs o
  have sz:=listing_size xs hv hx
  have v:xs.length≤Fintype.card X+2:=by omega
  have hp:p.2≤(Fintype.card X+2)^L:=by rw [←sz]; exact (hL b o xs).2.1
  have l:p.1.length≤(Fintype.card X+2)^(4*h) := by
    rw [show p.1.length=xs.length^((Executable.stock h).nodes b).length from writtenWords_length ..]
    exact (Nat.pow_le_pow_left v _).trans (Nat.pow_le_pow_right (by omega) (((Executable.stock h).pins_len b).le.trans b.sizes.1))
  have a:=wholeList_work f p.1 ((Fintype.card X+2)^K)
    (fun q hq=>(hK b rows xs o G q (fun _=>o) (fun _=>o) hq hv hx hr H hg hn).2)
  have pay:=a.trans (Nat.add_le_add_left (Nat.mul_le_mul_right ((Fintype.card X+2)^K+4) l) 1)
  change p.2+(wholeList f p.1).2+3≤_
  have eq:=Nat.add_le_add hp (Nat.add_le_add_right pay 3)
  exact (by omega : p.2+(wholeList f p.1).2+3≤(Fintype.card X+2)^L+((1+(Fintype.card X+2)^(4*h)*((Fintype.card X+2)^K+4))+3)).trans (hk _)
theorem shape_deck_coverage (b:Shape h) (rows:List ((X×X)×Bool)) (xs:List X) (o:X) (G:SimpleGraph X)
    (c:b.Clues X) (hv:∀x,x∈xs) (hx:xs.Nodup) (hr:rows.length≤Fintype.card X^2)
    (H:Represents (edgeVal (rowEdge rows)) G) (hg:G.Connected) (hn:2≤Fintype.card X) :
    ∃p, pegFun o p=c.1 ∧ (p,Shape.PreparedRow.rowRecords (b:=b) (g:=edgeVal (rowEdge rows)) (xs:=xs) (c:=c) o)
      ∈(compileShapeForests b rows xs o).1 := by
  have ow:=words_member o xs hv ((Executable.stock h).pins b) c.1
  obtain ⟨p,hp,e⟩:=existing_owner_record b o xs c.1 ow
  obtain ⟨_,hk⟩:=all_physical_row_forests h
  have ok:=(hk b rows xs o G p c.2.1 c.2.2 hp hv hx hr H hg hn).1
  have ec:(pegFun o p,c.2.1,c.2.2)=c:=by rw [e]
  rw [ec] at ok
  refine ⟨p,e,?_⟩
  change _∈(wholeList (fun q=>physicalDigitalForest b rows q xs o) _).1
  rw [wholeList_val]; exact List.mem_map.mpr ⟨p,hp,congrArg (Prod.mk p) ok⟩
/-- There is one fixed power for all the forests used by the search, *in total*,
and every required semantic row occurs with its genuine owner word. -/
theorem whole_actual_forest_deck (h:ℕ) : ∃k:ℕ,∀ {X:Type} [Fintype X] [DecidableEq X]
    (rows:List ((X×X)×Bool)) (xs:List X) (o:X) (G:SimpleGraph X), (∀x,x∈xs)→xs.Nodup→
    rows.length≤Fintype.card X^2→Represents (edgeVal (rowEdge rows)) G→G.Connected→2≤Fintype.card X→
    let d:=compileForestDeck h rows xs o
    d.2≤(Fintype.card X+2)^k ∧ ∀(b:Shape h) (c:b.Clues X), ∃arr:List (PegForest b X), ⟨b,arr⟩∈d.1 ∧
      ∃p, pegFun o p=c.1 ∧ (p,Shape.PreparedRow.rowRecords (b:=b) (g:=edgeVal (rowEdge rows)) (xs:=xs) (c:=c) o)∈arr := by
  obtain ⟨K,hK⟩:=all_shapes_cost h
  have n:=VisitGrowth.self (id:ℕ→ℕ); have z:=n.add (VisitGrowth.const 2)
  let S:=Executable.stock h
  obtain ⟨k,hk⟩:=(VisitGrowth.const 1).add ((VisitGrowth.const S.shape.length).mul ((z.pow K).add (VisitGrowth.const 4)))
  refine ⟨k,?_⟩; intro X _ _ rows xs o G hv hx hr H hg hn
  have bound (b:Shape h):=(hK b rows xs o G hv hx hr H hg hn)
  refine ⟨(sectionDeck_work (fun b=>compileShapeForests b rows xs o) S.shape _ bound).trans (hk _),?_⟩
  intro b c; refine ⟨(compileShapeForests b rows xs o).1,?_,shape_deck_coverage b rows xs o G c hv hx hr H hg hn⟩
  change _∈(sectionDeck (fun b=>compileShapeForests b rows xs o) S.shape).1
  rw [sectionDeck_val]; exact List.mem_map.mpr ⟨b,S.all b,rfl⟩
#print axioms whole_actual_forest_deck
#print axioms all_shapes_cost
#print axioms shape_deck_coverage
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter
