import KiwiLean.R412.SearchTapeMemo
import KiwiLean.R412.SearchRawFairWords

/-! Sequentially parse the independent Boolean stream once into physical
words in the printed key order. All later reads scan the same saved word
and copy its bits; even equal-address queries never resample. -/
set_option autoImplicit false
set_option maxHeartbeats 130000
namespace KiwiLean.R412.BitWork
variable {α:Type}

def popField : ℕ→Word→(Word×Word)×ℕ
  | 0,l=>(([],l),2)
  | _+1,[]=>(([],[]),2)
  | n+1,b::l=>let r:=popField n l;((b::r.1.1,r.1.2),r.2+3)

theorem popField_prefix (v tail:Word) :
    (popField v.length (v++tail)).1=(v,tail) := by
  induction v with
  | nil=>rfl
  | cons b v ih=>simp only [List.length_cons,List.cons_append,popField,ih]

theorem popField_work (n:ℕ) (l:Word) : (popField n l).2≤2+3*n := by
  induction n generalizing l with
  | zero=>rfl
  | succ n ih=>cases l with
    | nil=>simp [popField]
    | cons b t=>change (popField n t).2+3≤_;have H:=ih t;omega

def parseFields (w:ℕ) : List α→Word→(List (α×Word)×Word)×ℕ
  | [],l=>(([],l),2)
  | k::ks,l=>let h:=popField w l; let r:=parseFields w ks h.1.2
              (((k,h.1.1)::r.1.1,r.1.2),h.2+r.2+3)

def rawSequence {w:ℕ} (u:α→CoinField w) (keys:List α) := keys.flatMap (fun a=>List.ofFn (u a))

theorem parseFields_read {w:ℕ} (u:α→CoinField w) (keys:List α) (tail:Word) :
    (parseFields w keys (rawSequence u keys++tail)).1=(keys.map (fun k=>(k,List.ofFn (u k))),tail) := by
  induction keys with
  | nil=>rfl
  | cons k ks ih=>
    have H:=popField_prefix (List.ofFn (u k)) (rawSequence u ks++tail)
    rw [List.length_ofFn] at H
    simp only [rawSequence,List.flatMap_cons,List.append_assoc,parseFields] at ih H ⊢
    rw [H];dsimp only;rw [ih];rfl

theorem parseFields_work (w:ℕ) (keys:List α) (l:Word) :
    (parseFields w keys l).2≤2+keys.length*(5+3*w) := by
  induction keys generalizing l with
  | nil=>simp [parseFields]
  | cons k ks ih=>
    have H:=popField_work w l;have J:=ih (popField w l).1.2
    change (popField w l).2+(parseFields w ks (popField w l).1.2).2+3≤2+(ks.length+1)*(5+3*w)
    rw [Nat.succ_mul];omega

def fetchField (eq:α→α→Bool×ℕ) (w:ℕ) (keys:List (α×Word)) (i:α) :=
  let c:=firstCell eq [] i keys;let p:=popField w c.1
  (p.1.1,c.2+p.2+3)

theorem fetchField_read (eq:α→α→Bool×ℕ) (E:∀x y,(eq x y).1=true ↔ x=y)
    {w:ℕ} (u:α→CoinField w) (keys:List α) (tail:Word) (i:α) (hi:i∈keys) :
    (fetchField eq w (parseFields w keys (rawSequence u keys++tail)).1.1 i).1=List.ofFn (u i) := by
  let cells:=keys.map (fun k=>(k,List.ofFn (u k)))
  have F:(firstCell eq [] i cells).1=List.ofFn (u i) := by
    apply firstCell_valid eq E [] (fun k=>List.ofFn (u k))
    · intro p hp;obtain ⟨j,_,rfl⟩:=List.mem_map.mp hp;rfl
    simpa [cells,List.map_map,Function.comp_def] using hi
  change (popField w (firstCell eq [] i _).1).1.1=_
  rw [parseFields_read];change (popField w (firstCell eq [] i cells).1).1.1=_
  rw [F];have P:=congrArg Prod.fst (popField_prefix (List.ofFn (u i)) [])
  simpa only [List.length_ofFn,List.append_nil] using P

theorem fetchField_work (eq:α→α→Bool×ℕ) (w k:ℕ) (E:∀x y,(eq x y).2≤k)
    (keys:List (α×Word)) (i:α) :
    (fetchField eq w keys i).2≤(1+keys.length*(k+3))+(2+3*w)+3 :=
  Nat.add_le_add_right (Nat.add_le_add (firstCell_cost eq k E [] i keys) (popField_work w _)) 3

#print axioms parseFields_read
#print axioms parseFields_work
#print axioms fetchField_read
#print axioms fetchField_work
end KiwiLean.R412.BitWork
