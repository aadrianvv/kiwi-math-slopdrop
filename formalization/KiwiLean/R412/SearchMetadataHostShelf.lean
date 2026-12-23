import KiwiLean.R412.SearchMetadataDrawing
import KiwiLean.R412.SearchMetadataHostBoard
/-! An actual pre-input stock of all drawing/socket/form tables.
Only this finite list depends on the named fixed host. A source
program retrieves its unique entry by a charged bounded scan; proofs
reindex the payload and never inspect a source graph or LP point. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 450000
universe u v
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
variable {A:Type u} {C:A→Type v} [DecidableEq A]
def depScan (key:A) (k:ℕ) : List ((a:A)×C a)→Option (C key)×ℕ
  | []=>(none,1)
  | a::r=>if e:a.1=key then (some (e ▸ a.2),k+5)
                      else let v:=depScan key k r;(v.1,v.2+k+5)
theorem depScan_on (f:(a:A)→C a) (as:List A) (key:A) (k:ℕ) (H:key∈as):
    (depScan key k (as.map (fun a=>(⟨a,f a⟩:(a:A)×C a)))).1=some (f key) := by
  induction as with
  | nil=>simp at H
  | cons a r ih=>
    by_cases E:a=key
    · subst key;simp [depScan]
    · have R:key∈r:=(List.mem_cons.mp H).resolve_left (Ne.symm E)
      simpa only [List.map_cons,depScan,dite_eq_right E] using ih R
theorem depScan_fee (l:List ((a:A)×C a)) (key:A) (k:ℕ):
    (depScan key k l).2≤1+l.length*(k+5) := by
  induction l with
  | nil=>simp [depScan]
  | cons a r ih=>
    rw [List.length_cons,Nat.succ_mul]
    by_cases E:a.1=key
    · simp only [depScan,dite_eq_left E];omega
    · simp only [depScan,dite_eq_right E];omega
open Adaptive ForestMeter
open scoped Classical
variable {V E:Type} [Fintype V] [Fintype E] {h:ℕ} (H:Diagram V E)
abbrev ShelfKey (h:ℕ) := (b:Shape h)×b.Script
structure HostTile (q:ShelfKey h) where
  place:Placement H q.1
  sockets:place.SocketDeck
  forms:List (Fin q.2.1.val × Option (q.1.Palette×FormBox q.1.Cells))
  rules:List (q.1.Cells×Option (q.1.Nodes×q.1.Nodes))
  words:List (q.1.BoardKey×q.1.BoardAdvice)
  edges:List q.1.Cells
  picks:List (Fin q.2.1.val)
noncomputable def freezeTile (q:ShelfKey h) (p:Placement H q.1) : HostTile H q :=
  ⟨p,p.socketDeck,panelTable q.2,q.1.ruleEnds,q.1.boardBook,q.1.standardWords.edges,(physicalRange q.2.1.val).1⟩
noncomputable def tileStock (h:ℕ) : List ((q:ShelfKey h)×Option (HostTile H q)) :=
  Finset.univ.toList.map fun q=>⟨q,(placementBook H q.1).map (freezeTile H q)⟩
noncomputable def fetchTile (q:ShelfKey h) (k:ℕ) : Option (HostTile H q)×ℕ := by
  classical
  let z:=depScan q k (tileStock H h)
  exact (z.1.join,z.2+4)
theorem fetchTile_actual (q:ShelfKey h) (k:ℕ):
    (fetchTile H q k).1=(placementBook H q.1).map (freezeTile H q) ∧
    (fetchTile H q k).2≤1+Fintype.card (ShelfKey h)*(k+5)+4 := by
  classical
  have B:=depScan_on (fun a:ShelfKey h=>(placementBook H a.1).map (freezeTile H a))
    Finset.univ.toList q k (Finset.mem_toList.mpr (Finset.mem_univ _))
  have L:(tileStock H h).length=Fintype.card (ShelfKey h):=by simp only [tileStock,List.length_map,Finset.length_toList,Finset.card_univ]
  have F:=depScan_fee (tileStock H h) q k;rw [L] at F
  exact ⟨congrArg Option.join B,Nat.add_le_add_right F 4⟩
theorem fetchTile_at (q:ShelfKey h) (p:Placement H q.1) (hp:placementBook H q.1=some p) (k:ℕ):
    (fetchTile H q k).1=some (freezeTile H q p) := by rw [(fetchTile_actual H q k).1,hp];rfl
#print axioms fetchTile_actual
#print axioms fetchTile_at
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
