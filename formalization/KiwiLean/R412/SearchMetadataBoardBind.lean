import KiwiLean.R412.SearchMetadataBoardDeck
/-! Bind the actual retrieved records to the semantic finite Board, all of
its leg triples, and every trigger, with fixed-host route and leg counts. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 420000
namespace KiwiLean.R412.Routing.Diagram.Search.BoardMeter
open Bump.Exact
variable {X L E:Type}
abbrev Records (X L E:Type):=List (Route L×ChartWord X E×Bool)
structure Models (Z:Board X L E) (get:X→X→Records X L E×ℕ) : Prop where
  keys : ∀x y p,p∈Z.routes x y ↔ ∃q∈(get x y).1,q.1=p
  pieces : ∀x y q,q∈(get x y).1→q.2.1.parts=Z.parts x y q.1
  trigger : ∀x y q,q∈(get x y).1→q.2.2=Z.trigger x y q.1
structure Fits (get:X→X→Records X L E×ℕ) (s k:ℕ) : Prop where
  rows:∀x y,(get x y).1.length≤s
  legs:∀x y q,q∈(get x y).1→q.2.1.length≤s
  fee:∀x y,(get x y).2≤k
end KiwiLean.R412.Routing.Diagram.Search.BoardMeter
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Spread Stretch.Cone.Run BitWork StaticMeter ForestMeter BoardMeter
variable {X:Type} [Fintype X] [DecidableEq X] {h D:ℕ} {b:Shape h} {g:Adj X}
  {xs:List X} {c:b.Clues X} (w:b.PreparedRow g xs c D)
variable (o:X) (tag:b.Points (X:=X)→b.Palette×ℕ) (r:b.Cells→b.Points (X:=X)→Half×ℕ)
noncomputable def actualBoardReader (k:ℕ) :=
  let s:=b.boardDeck o b.boardBook tag r (20000*stepD (b:=b) (D:=D)) k (b.points xs)
  b.boardDeckRead s.1 k
theorem boardReader_models (k:ℕ) (T:∀z,(tag z).1=w.tag z) (R:∀e z,(r e z).1.read=w.feed e z)
    (hx:∀z,z∈xs) :
    Models (w.rawBoard b.standardWords (Route.candidates b.RawRays))
      (actualBoardReader (b:=b) (D:=D) (xs:=xs) o tag r k) := by
  let Z:=w.rawBoard b.standardWords (Route.candidates b.RawRays)
  let get:=actualBoardReader (b:=b) (D:=D) (xs:=xs) o tag r k
  have E (x y): (get x y).1=(b.templateRoutes (w.tag x) (w.tag y)).map
      (fun a=>(a,b.standardWords.full w.tag x y a,Z.trigger x y a)) :=
    (b.boardDeckRead_exact o b.boardBook tag r _ k (b.points xs) (b.points_complete hx) x y).trans
      (w.metadata_board_rows o tag r T R k x y)
  constructor
  · intro x y p
    have B:p∈Z.routes x y ↔p∈b.templateRoutes (w.tag x) (w.tag y):=by
      change p∈b.chartSet w.tag _ x y ↔ _
      rw [←b.templateRoutes_actual w.tag x y,List.mem_toFinset]
    change _↔∃q∈(get x y).1,_
    rw [B,E]
    constructor
    · intro h;exact ⟨_,List.mem_map.mpr ⟨p,h,rfl⟩,rfl⟩
    · rintro ⟨u,hu,eq⟩
      obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hu
      exact eq ▸ hv
  · intro x y p hp
    change p∈(get x y).1 at hp
    rw [E,List.mem_map] at hp
    obtain ⟨q,_,rfl⟩:=hp;rfl
  · intro x y p hp
    change p∈(get x y).1 at hp
    rw [E,List.mem_map] at hp
    obtain ⟨q,_,rfl⟩:=hp;rfl
omit [Fintype X] in
theorem boardReader_fits (k:ℕ) (hx:∀z,z∈xs) :
    Fits (actualBoardReader (b:=b) (D:=D) (xs:=xs) o tag r k) (boardShelf h)
      ((3*((b.points xs).length^2)+1)*(2*k+3)+4) := by
  let t:=fun x=>(tag x).1
  let xs':=b.points xs;let d:=20000*stepD (b:=b) (D:=D)
  let deck:=(b.boardDeck o b.boardBook tag r d k xs').1;let get:=b.boardDeckRead deck k
  have size:deck.length=xs'.length^2:=by
    simp only [deck,boardDeck,wholeList_val,List.length_map,crossRecords_val,List.length_product,pow_two]
  have E (x y): (get x y).1=(b.templateRoutes (t x) (t y)).map (fun a=>
      (a,b.standardWords.full t x y a,(chartTrigger y.isRight d r (b.standardWords.full t x y a)).1)) :=
    (b.boardDeckRead_exact o b.boardBook tag r _ k xs' (b.points_complete hx) x y).trans (b.emitBoard_val ..)
  constructor
  · intro x y
    change (get x y).1.length≤_
    rw [E,List.length_map]
    let key:b.BoardKey:=(t x,t y,b.token false x,b.token true y)
    simpa only [adviceWords,List.length_map,key] using (b.adviceBounds key).1
  · intro x y p hp
    change p∈(get x y).1 at hp
    rw [E,List.mem_map] at hp;obtain ⟨q,hq,rfl⟩:=hp
    let key:b.BoardKey:=(t x,t y,b.token false x,b.token true y)
    let v:=b.chartTemplate (t x) (b.token false x) (b.token true y) q
    have M:(q,v)∈b.adviceWords key:=List.mem_map.mpr ⟨q,hq,rfl⟩
    have U:=congrArg List.length (b.substitute_template o t x y q)
    rw [List.length_map] at U
    exact U.symm.le.trans ((b.adviceBounds key).2 (q,v) M)
  · intro x y;exact (b.boardDeckRead_fee deck k x y).trans_eq (by rw [size])
#print axioms boardReader_models
#print axioms boardReader_fits
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
