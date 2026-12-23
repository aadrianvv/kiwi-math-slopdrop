import KiwiLean.R412.SearchMetadataFinishArrays
import KiwiLean.R412.SearchTerminalFrame
/-! All topology accesses in the rendered path and toll are real sequential
reads of the prepared edge/gap arrays. The first-match search owns the
cost of *every* failed edge tested, even on a bad accepted row. -/
set_option autoImplicit false
set_option maxHeartbeats 260000
namespace KiwiLean.R412.BitWork
open Routing Diagram.Search.StaticMeter
variable {n z e f y v:ℕ} (a:FinishArrays n e f y z v) (w:ℕ)
def payPiece (g:Fin f):List (Fin e)→Option (Fin e)×ℕ
  | []=>(none,1)
  | i::xs=>let p:=a.edge.atId w i
            if p.1.piece=g then (some i,p.2+f+2)
            else let t:=payPiece g xs;(t.1,p.2+f+2+t.2)
theorem payPiece_value (g:Fin f) (xs:List (Fin e)):
    (payPiece a w g xs).1=(findPiece (fun i=>(a.edge.atId w i).1.piece) g xs).1 := by
  induction xs with
  | nil=>rfl
  | cons i l h=>by_cases b:(a.edge.atId w i).1.piece=g <;> simp [payPiece,findPiece,b,h]
def pieceTime (len f E:ℕ):=1+len*(E+f+2)
theorem payPiece_cost (g:Fin f) (xs:List (Fin e)):
    (payPiece a w g xs).2≤pieceTime xs.length f (finishLookupBill e f y v w) := by
  induction xs with
  | nil=>simp [payPiece,pieceTime]
  | cons i l ih=>
    have H:=(a.lookup_fee w).1 i
    unfold pieceTime at *
    rw [List.length_cons,Nat.succ_mul]
    by_cases b:(a.edge.atId w i).1.piece=g <;> simp only [payPiece,b,ite_false,ite_true];all_goals omega
def payPath (xs:List (Fin e)) (order:Fin e→List (Fin n)×ℕ) (g:Fin f):
    List (Fin n⊕Fin z)×ℕ :=
  let p:=payPiece a w g xs
  match p.1 with
  | none=>let h:=a.gap.atId w g;([h.1.src,h.1.dst],p.2+h.2+5)
  | some i=>let r:=order i;let q:=a.edge.atId w i
            let h:=a.gap.atId w g
            (r.1.map Sum.inl++(if q.1.closed then [] else [h.1.dst]),
              p.2+r.2+q.2+h.2+(r.1.length+1)*(n+z+1)+7)
def payToll (xs:List (Fin e)) (dist:Fin n→Fin n→ℕ×ℕ) (N:ℕ)
    (g:Fin f) (x b:Fin n⊕Fin z):ℕ×ℕ :=
  let p:=payPiece a w g xs
  match p.1,x,b with
  | some _,.inl i,.inl j=>let q:=dist i j;(q.1,p.2+q.2+3)
  | _,_,_=>(N,p.2+3)
theorem payPath_value (xs:List (Fin e)) (order:Fin e→List (Fin n)×ℕ) (g:Fin f):
    (payPath a w xs order g).1=(framePathPaid xs (fun i=>(a.edge.atId w i).1.piece)
      (fun i=>(a.gap.atId w i).1.src) (fun i=>(a.gap.atId w i).1.dst)
      (fun i=>(a.edge.atId w i).1.closed) order g).1 := by
  unfold payPath framePathPaid;dsimp only;rw [payPiece_value]
  cases (findPiece _ g xs).1 <;> rfl
theorem payToll_value (xs:List (Fin e)) (dist:Fin n→Fin n→ℕ×ℕ) (N:ℕ)
    (g:Fin f) (x b:Fin n⊕Fin z):
    (payToll a w xs dist N g x b).1=(frameFeePaid xs (fun i=>(a.edge.atId w i).1.piece) dist N g x b).1 := by
  unfold payToll frameFeePaid;dsimp only;rw [payPiece_value]
  cases (findPiece _ g xs).1 <;> cases x <;> cases b <;>rfl
def pathTime (n z q f P K E:ℕ):=pieceTime q f E+K+E+E+(P+1)*(n+z+1)+7
theorem payPath_cost (xs:List (Fin e)) (order:Fin e→List (Fin n)×ℕ) (g:Fin f) (P K:ℕ)
    (hp:∀i,(order i).1.length≤P) (hk:∀i,(order i).2≤K):
    (payPath a w xs order g).1.length≤P+2 ∧
    (payPath a w xs order g).2≤pathTime n z xs.length f P K (finishLookupBill e f y v w) := by
  have C:=payPiece_cost a w g xs
  have G:=(a.lookup_fee w).2.1 g
  unfold payPath pathTime;dsimp only;split
  · simp only [List.length_cons,List.length_nil];omega
  · rename_i i h
    have I:=(a.lookup_fee w).1 i;have O:=hk i;have L:=hp i
    have M:=Nat.mul_le_mul_right (n+z+1) (Nat.add_le_add_right L 1)
    refine ⟨?_,by omega⟩
    rw [List.length_append,List.length_map];split <;> simp only [List.length_cons,List.length_nil] <;>omega
theorem payToll_cost (xs:List (Fin e)) (dist:Fin n→Fin n→ℕ×ℕ) (N B L:ℕ)
    (hb:∀i j,(dist i j).1≤B) (hc:∀i j,(dist i j).2≤L)
    (g:Fin f) (x b:Fin n⊕Fin z):
    (payToll a w xs dist N g x b).1≤max N B ∧
    (payToll a w xs dist N g x b).2≤pieceTime xs.length f (finishLookupBill e f y v w)+L+3 := by
  have C:=payPiece_cost a w g xs
  unfold payToll;dsimp only
  cases (payPiece a w g xs).1 <;> cases x <;> cases b <;> dsimp only
  all_goals first | exact ⟨le_max_left ..,by omega⟩ | exact ⟨(hb _ _).trans (le_max_right ..),Nat.add_le_add_right (Nat.add_le_add C (hc _ _)) 3⟩
#print axioms payPiece_value
#print axioms payPath_value
#print axioms payToll_value
#print axioms payPath_cost
#print axioms payToll_cost
end KiwiLean.R412.BitWork
