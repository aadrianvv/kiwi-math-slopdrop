import KiwiLean.S0047.EnlargedLowTarget
import KiwiLean.S0047.EnlargedLiteralPackingTarget
/-! Restore the fifth distinguished column, the cyclic six-box bottom and
the real fitted arm. No resorting is permitted until all slots have been added. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ShortTail ShortTail.Greedy Shape Shape.ArmPacket
lemma remain_restore : ∀{xs ys:List ℕ}, Fits ys (xs.map (min 4)) →
    (remain xs ys).length=ys.length ∧ (remain xs ys).zipWith (·+·) ys=xs
 | [],_,e=>by cases e;simp [remain]
 | a::xs,_,e=>by
    cases e with
    | @cons v _ vs _ hv f =>
      obtain ⟨len,recov⟩:=remain_restore f
      have va:v≤a:=hv.trans (min_le_right _ _)
      simp [remain,len,recov,Nat.sub_add_cancel va]

def lowShort (ys:List ℕ) :List ℕ:=6::0::0::0::ys

lemma low_short_shape (ys:List ℕ) (cap:∀i∈ys,i≤4):
    columnShape (lowShort ys)=hAdd (rect 6 1) (tailDiagram ys):=by
  rw [←pile_short ys cap]
  apply eq_of_rows;intro i
  simp only [lowShort,columnShape_rowLen,hAdd_row,rect_row,List.countP_cons,decide_eq_true_eq]
  simp [Nat.add_comm]

lemma ofFn_getD_length {l:List ℕ} {w:ℕ} (e:l.length=w):
    List.ofFn (fun j:Fin w=>l.getD j.val 0)=l:=by
  subst w
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (Fin.isLt _),Option.getD_some] using (List.ofFn_getElem (xs:=l))

lemma add_slot_list {w:ℕ} (x y:Fin w→ℕ):
    List.ofFn (fun j=>x j+y j)=(List.ofFn x).zipWith (·+·) (List.ofFn y):=by
  apply List.ext_getElem
  · simp
  · intro j h h';simp [List.getElem_ofFn,List.getElem_zipWith]

theorem low_restore {h₁ h₂ h₃ q q₅:ℕ} (μ:YoungDiagram) (l ys:List ℕ)
    (rows:μ.rowLens=h₁::h₂::h₃::q::q₅::l) (six:6≤h₁)
    (F:Fits ys (l.map (min 4))):
    let w:=(h₁-6)::h₂::h₃::q::remain l ys
    let bot:=fun j:Fin w.length=>(lowShort ys).getD j.val 0
    layout (Fin.cases q₅ (fun j=>w.get j+bot j))=μ.transpose ∧
    layout (Fin.cases 0 bot)=columnShape (lowShort ys):=by
  let w:=(h₁-6)::h₂::h₃::q::remain l ys
  let bot:=fun j:Fin w.length=>(lowShort ys).getD j.val 0
  have P:=remain_restore F
  have eq:(lowShort ys).length=w.length:=by simp [lowShort,w,P.1]
  have B:List.ofFn bot=lowShort ys:=ofFn_getD_length eq
  have C:List.ofFn (fun j=>w.get j+bot j)=h₁::h₂::h₃::q::l:=by
    rw [add_slot_list,List.ofFn_get,B]
    simp [w,lowShort,P.2,Nat.sub_add_cancel six]
  constructor
  · change columnShape (List.ofFn (Fin.cases q₅ (fun j=>w.get j+bot j)))=μ.transpose
    rw [List.ofFn_succ]
    simp only [Fin.cases_zero,Fin.cases_succ,C]
    rw [←original_columns μ.transpose,YoungDiagram.transpose_transpose,rows]
    apply eq_of_rows;intro i
    simp only [columnShape_rowLen,List.countP_cons,decide_eq_true_eq]
    omega
  · change layout (Fin.cases 0 bot)=_
    rw [leading_zero,layout,B]

#print axioms low_restore
end
end KiwiLean.S0047.ColumnLR
