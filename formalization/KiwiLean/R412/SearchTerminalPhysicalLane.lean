import KiwiLean.R412.SearchTerminalGreedy
import KiwiLean.R412.SearchTerminalDisplay

/-! The exact displayed lane from measured vertex rows. Build only
occupied numerical keys, and respect the distinguished left and right
endpoints, including degenerate closed roads. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Routing Perturbation.Exact
variable {n e : ℕ}

def filterRows (onEdge : Fin n→Bool×ℕ) : List (Fin n)→List (Fin n)×ℕ
  | []=>([],1)
  | x::xs=>let p:=onEdge x;let r:=filterRows onEdge xs
           (if p.1 then x::r.1 else r.1,p.2+r.2+3)

theorem filterRows_read (onEdge : Fin n→Bool×ℕ) (rows : List (Fin n)) :
    (filterRows onEdge rows).1=rows.filter (fun x=>(onEdge x).1) := by
  induction rows with
  | nil=>rfl
  | cons x xs ih=>simp only [filterRows,List.filter_cons,ih]

def collectKeys (key : Fin n→Word×ℕ) : List (Fin n)→List Word×ℕ
  | []=>([],1)
  | x::xs=>let p:=key x;let r:=collectKeys key xs
           (p.1::r.1,p.2+r.2+2)

theorem collectKeys_read (key : Fin n→Word×ℕ) (rows : List (Fin n)) :
    (collectKeys key rows).1=rows.map (fun x=>(key x).1) := by
  induction rows with
  | nil=>rfl
  | cons x xs ih=>simp only [collectKeys,List.map_cons,ih]

def terminalLane (rows : List (Fin n)) (onEdge : Fin n→Bool×ℕ)
    (pos : Fin n→Fraction×ℕ) (U : Fraction×ℕ) (left right : Fin n) (closed : Bool)
    (d : Fin n→Fin n→ℕ×ℕ) : List (Fin n)×ℕ :=
  let r:=filterRows onEdge rows
  let ix:=fun x=>terminalIndex (pos x) U
  let v:=collectKeys ix r.1
  let q:=maxKey v.1
  let top:=plus q.1 [false,true]
  let key:=keyWord top.1 ix left right closed
  let w:=collectKeys key r.1
  let s:=sortedKeys w.1
  let out:=terminalBinsOrder d r.1 key s.1
  (out.1,r.2+v.2+q.2+top.2+w.2+s.2+out.2+4)

theorem terminalLane_ofDisplay (rows : List (Fin n)) (onEdge : Fin n→Bool×ℕ)
    (pos : Fin n→Fraction×ℕ) (U : Fraction×ℕ) (left right : Fin n) (closed : Bool)
    (d : Fin n→Fin n→ℕ×ℕ) (Z : Display (Fin n) (Fin e)) (i : Fin e)
    (hm : ∀ x,(onEdge x).1=Z.onEdge i x) (hp : ∀ x,(pos x).1.read=Z.pos i x) :
    (terminalLane rows onEdge pos U left right closed d).1=
      (Lane.ofDisplay Z rows U.1.read i left right closed).greedy (fun x y=>(d x y).1) := by
  let L:=Lane.ofDisplay Z rows U.1.read i left right closed
  let r:=filterRows onEdge rows
  let ix:=fun x=>terminalIndex (pos x) U
  let v:=collectKeys ix r.1
  let q:=maxKey v.1
  let top:=plus q.1 [false,true]
  let key:=keyWord top.1 ix left right closed
  have H : r.1=L.rows:=by simp [r,L,Lane.ofDisplay,filterRows_read,hm]
  have IX (x : Fin n) : value (ix x).1=⌊Z.pos i x/(4*U.1.read)⌋₊:=by simp [ix,terminalIndex_read,hp]
  have M : value q.1=(L.rows.toFinset).sup (fun x=>⌊Z.pos i x/(4*U.1.read)⌋₊) := by
    change value (maxKey v.1).1=_
    rw [maxKey_read,show v.1=r.1.map (fun x=>(ix x).1) from collectKeys_read _ _,H]
    apply le_antisymm
    · apply Finset.sup_le
      intro w hw
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hw)
      rw [IX]
      exact Finset.le_sup (f:=fun x=>⌊Z.pos i x/(4*U.1.read)⌋₊) (List.mem_toFinset.mpr hx)
    · apply Finset.sup_le
      intro x hx
      rw [←IX]
      exact Finset.le_sup (f:=value) (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,List.mem_toFinset.mp hx,rfl⟩))
  have K (x : Fin n) : value (key x).1=L.key x := by
    rw [show value (key x).1=value (keyWord top.1 ix left right closed x).1 from rfl,keyWord_read,IX]
    simp only [top,plus_value,M,show value [false,true]=2 by decide]
    rfl
  change (terminalBinsOrder d r.1 key (sortedKeys (collectKeys key r.1).1).1).1=_
  rw [collectKeys_read,H]
  exact terminalLane_read L d key K

#print axioms terminalLane_ofDisplay
end KiwiLean.R412.BitWork
