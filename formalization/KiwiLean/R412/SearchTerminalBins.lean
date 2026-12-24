import KiwiLean.R412.SearchTerminalKeys
import KiwiLean.R412.SearchGreedyMeasured

/-! The populated-key order is exactly the original Lane slot order.
Endpoint tags are explicit and the top key is the maximum occupied
index plus two, not a scan of all intermediate bins. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Routing
variable {n : ℕ}

def maxKey : List Word→Word×ℕ
  | []=>([],1)
  | x::xs=>let p:=maxKey xs;let q:=wordLT p.1 x
           (if q.1 then x else p.1,p.2+q.2+2)

theorem maxKey_read (xs : List Word) : value (maxKey xs).1=xs.toFinset.sup value := by
  induction xs with
  | nil=>simp [maxKey,value]
  | cons x xs ih=>
    rw [List.toFinset_cons,Finset.sup_insert]
    unfold maxKey
    dsimp only
    split
    · next h=>rw [←ih,max_eq_left (le_of_lt ((wordLT_read _ _).mp h))]
    · next h=>
      have H : value x≤value (maxKey xs).1 := le_of_not_gt (fun z=>h ((wordLT_read _ _).mpr z))
      rw [←ih,max_eq_right H]

def wordEq (a b : Word) : Bool×ℕ :=
  let p:=wordLT a b
  let q:=wordLT b a
  (!p.1 && !q.1,p.2+q.2+3)

theorem wordEq_read (a b : Word) : (wordEq a b).1=true ↔ value a=value b := by
  have P:=wordLT_read a b
  have Q:=wordLT_read b a
  unfold wordEq
  cases h:(wordLT a b).1 <;> cases k:(wordLT b a).1 <;> simp_all <;> omega

def keyWord (top : Word) (index : Fin n→Word×ℕ) (left right : Fin n) (closed : Bool)
    (x : Fin n) : Word×ℕ :=
  if x=left then ([],1) else if closed&&decide (x=right) then
    (top,top.length+2) else
    let a:=index x
    let q:=plus a.1 [true]
    (q.1,a.2+q.2+2)

theorem keyWord_read (top : Word) (index : Fin n→Word×ℕ) (left right : Fin n) (closed : Bool)
    (x : Fin n) : value (keyWord top index left right closed x).1=
      if x=left then 0 else if closed=true ∧ x=right then value top else value (index x).1+1 := by
  unfold keyWord
  split
  · rfl
  · cases closed <;> by_cases h:x=right <;> simp [h,plus_value,value]

theorem sortedKeys_sort (xs : List Word) :
    (sortedKeys xs).1.map value=(xs.map value).toFinset.sort := by
  apply List.Pairwise.eq_of_mem_iff (sortedKeys_sorted xs)
  · exact (Finset.sortedLT_sort ((xs.map value).toFinset)).pairwise
  · intro a
    rw [sortedKeys_mem]
    simp

def keyGroup (rows : List (Fin n)) (key : Fin n→Word×ℕ) (target : Word) : List (Fin n) :=
  rows.dedup.filter (fun x=>(wordEq (key x).1 target).1)

theorem keyGroup_read (rows : List (Fin n)) (key : Fin n→Word×ℕ) (target : Word) :
    keyGroup rows key target=rows.dedup.filter (fun x=>decide (value (key x).1=value target)) := by
  unfold keyGroup
  congr 1
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [wordEq_read,decide_eq_true_eq]

/-- Every distinct occupied word corresponds to an actual numerical key,
with exactly the source row order, even when the words are noncanonical. -/
theorem laneKeys_read (L : Lane (Fin n)) (key : Fin n→Word×ℕ)
    (h : ∀ x,value (key x).1=L.key x) :
    (sortedKeys (L.rows.map (fun x=>(key x).1))).1.map value=(L.rows.toFinset.image L.key).sort := by
  rw [sortedKeys_sort,List.map_map]
  congr 1
  ext i
  simp [Function.comp_def,h]

#print axioms maxKey_read
#print axioms laneKeys_read
end KiwiLean.R412.BitWork
