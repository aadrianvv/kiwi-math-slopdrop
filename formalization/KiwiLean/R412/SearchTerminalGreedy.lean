import KiwiLean.R412.SearchTerminalBins
import KiwiLean.R412.SearchTerminalKeyCosts

/-! The terminal order reads exactly the bins in numerical key order
and runs the same first-minimum greedy insertion. No nonexistent
positions between occupied keys are visited. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Routing
variable {n : ℕ}

def terminalGreedy (d : Fin n→Fin n→ℕ×ℕ) : List (Fin n)→List (Fin n)×ℕ
  | []=>([],1)
  | x::r=>Greedy.runQ d r.length [x] r

theorem terminalGreedy_read (d : Fin n→Fin n→ℕ×ℕ) (rows : List (Fin n)) :
    (terminalGreedy d rows).1=Greedy.order (fun x y=>(d x y).1) rows := by
  cases rows
  · rfl
  · exact Greedy.runQ_read _ _ _ _

def groupScan (key : Fin n→Word×ℕ) (target : Word) : List (Fin n)→List (Fin n)×ℕ
  | []=>([],1)
  | x::xs=>let p:=key x;let q:=wordEq p.1 target;let r:=groupScan key target xs
           (if q.1 then x::r.1 else r.1,p.2+q.2+r.2+3)

theorem groupScan_read (key : Fin n→Word×ℕ) (target : Word) (xs : List (Fin n)) :
    (groupScan key target xs).1=xs.filter (fun x=>(wordEq (key x).1 target).1) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [groupScan,List.filter_cons,ih]

def groupPaid (rows : List (Fin n)) (key : Fin n→Word×ℕ) (target : Word) :=
  let t:=groupScan key target rows.dedup
  (t.1,t.2+(rows.length+1)^2*(n+1))

theorem groupPaid_read (rows : List (Fin n)) (key : Fin n→Word×ℕ) (target : Word) :
    (groupPaid rows key target).1=keyGroup rows key target:=groupScan_read _ _ _

def terminalBinsOrder (d : Fin n→Fin n→ℕ×ℕ) (rows : List (Fin n)) (key : Fin n→Word×ℕ) :
    List Word→List (Fin n)×ℕ
  | []=>([],1)
  | w::ws=>
    let g:=groupPaid rows key w
    let a:=terminalGreedy d g.1
    let r:=terminalBinsOrder d rows key ws
    (a.1++r.1,a.2+r.2+g.2+(a.1.length+1)*(n+1)+3)

theorem terminalBinsOrder_read (d : Fin n→Fin n→ℕ×ℕ) (rows : List (Fin n)) (key : Fin n→Word×ℕ)
    (ws : List Word) :
    (terminalBinsOrder d rows key ws).1=
      ((ws.map value).map (fun i=>Greedy.order (fun x y=>(d x y).1)
        (rows.dedup.filter fun x=>decide (value (key x).1=i)))).flatten := by
  induction ws with
  | nil=>rfl
  | cons w ws ih=>simp only [terminalBinsOrder,List.map_cons,List.flatten_cons,terminalGreedy_read,groupPaid_read,keyGroup_read,ih]

theorem lane_greedy_by_key (L : Lane (Fin n)) (d : Fin n→Fin n→ℕ) :
    L.greedy d=
      (((L.rows.toFinset.image L.key).sort).map fun i=>Greedy.order d
        (L.rows.dedup.filter fun x=>decide (L.key x=i))).flatten := by
  unfold Lane.greedy Lane.order
  congr 1
  let ks:=(L.rows.toFinset.image L.key).sort
  have H : ks.length=L.count := by simp [ks,Lane.count]
  apply List.ext_get
  · simp [Lane.count]
  · intro j h₁ h₂
    have hj : j<L.count := by simpa using h₁
    simp [Lane.group,Lane.slot,hj]

theorem terminalLane_read (L : Lane (Fin n)) (d : Fin n→Fin n→ℕ×ℕ) (key : Fin n→Word×ℕ)
    (h : ∀ x,value (key x).1=L.key x) :
    (terminalBinsOrder d L.rows key (sortedKeys (L.rows.map (fun x=>(key x).1))).1).1=
    L.greedy (fun x y=>(d x y).1) := by
  rw [terminalBinsOrder_read,laneKeys_read L key h,lane_greedy_by_key]
  simp only [h]

#print axioms terminalLane_read
end KiwiLean.R412.BitWork
