import KiwiLean.S0047.EnlargedReservedArray
import KiwiLean.S0047.EnlargedProjectedTail
import KiwiLean.S0047.EnlargedHighTarget
/-! Raw physical columns after undoing the two front reservations and
restoring the parity-designated ninth column. All comparisons are of
the original partition, not of an arbitrary partition of the same size. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ShortTail ShortTail.Greedy Shape Shape.ArmPacket

def slots (top tail ys:List ℕ):= (top++tail).zip (List.replicate top.length 0++ys)

lemma slots_eq (top tail ys:List ℕ):
    slots top tail ys=top.map (fun x=>(x,0))++tail.zip ys:=by
  induction top with
  | nil=>rfl
  | cons h t ih=>
    simpa only [slots,List.length_cons,List.replicate_succ,List.cons_append,List.zip_cons_cons,List.map_cons,List.cons.injEq,true_and] using ih

lemma fitted_zip : ∀{tail ys:List ℕ},Fits ys (tail.map (min 4))→
    (tail.zip ys).map Prod.fst=tail ∧ (tail.zip ys).map Prod.snd=ys ∧
     ∀v∈tail.zip ys,v.2≤v.1
 | [],_,F=>by cases F;simp
 | x::xs,_,F=>by
   cases F with
   | @cons y _ zz _ B R=>
     obtain ⟨A,C,D⟩:=fitted_zip R
     simp only [List.zip_cons_cons,List.map_cons,A,C,true_and,List.mem_cons]
     intro v h;rcases h with rfl|v;exact B.trans (min_le_right _ _);exact D _ v

lemma slot_parts (top tail ys:List ℕ) (F:Fits ys (tail.map (min 4))):
    (slots top tail ys).map Prod.fst=top++tail ∧
    (slots top tail ys).map Prod.snd=List.replicate top.length 0++ys ∧
    ∀v∈slots top tail ys,v.2≤v.1:=by
  obtain ⟨A,B,C⟩:=fitted_zip F
  rw [slots_eq];simp only [List.map_append,List.map_map,A,B]
  have Fst:List.map (Prod.fst ∘ (fun (x:ℕ)=>(x,0))) top=top:=by simp [Function.comp_def]
  have Snd:List.map (Prod.snd ∘ (fun (x:ℕ)=>(x,0))) top=List.replicate top.length 0:=by simp [Function.comp_def]
  refine ⟨by rw [Fst],by rw [Snd],?_⟩
  intro v hv;rcases List.mem_append.mp hv with u|u
  · obtain ⟨x,_,rfl⟩:=List.mem_map.mp u;exact Nat.zero_le _
  · exact C v u

lemma pile_short (ys:List ℕ) (cap:∀i∈ys,i≤4):columnShape ys=tailDiagram ys:=by
  apply eq_of_rows;intro i
  rw [columnShape_rowLen,tailDiagram,four_row,val]
  induction ys with
  | nil=>simp
  | cons x xs ih=>
    have h:=cap x (by simp)
    have S:=ih (fun u hu=>cap u (List.mem_cons_of_mem _ hu))
    simp only [List.countP_cons,decide_eq_true_eq,List.count_cons]
    interval_cases x <;>simp at * <;>split_ifs at * <;>omega

lemma padded_short (ys:List ℕ) (c:ℕ) (cap:∀i∈ys,i≤4):columnShape (List.replicate c 0++ys)=tailDiagram ys:=by
  rw [←pile_short ys cap];apply eq_of_rows;intro i
  simp [columnShape_rowLen,List.countP_append]

lemma literal_target {r h₁ h₂:ℕ} (μ:YoungDiagram) (pre ys:List ℕ)
    (lead:μ.transpose.rowLens.take 8=h₁::h₂::pre) (one:3≤h₁) (two:2≤h₂)
    (F:Fits ys ((skipColumn (μ.transpose.rowLens.drop 8) (paritySkip r)).map (min 4))):
    let l:=μ.transpose.rowLens.drop 8
    let L:=slots ((h₁-3)::(h₂-2)::pre) (skipColumn l (paritySkip r)) ys
    layout (targetReal (deleted r l) L)=μ:=by
  let l:=μ.transpose.rowLens.drop 8;let T:=skipColumn l (paritySkip r)
  let L:=slots ((h₁-3)::(h₂-2)::pre) T ys
  have P: L.map Prod.fst=((h₁-3)::(h₂-2)::pre)++T:=(slot_parts _ _ _ F).1
  have length:2≤L.length:=by have M:=congrArg List.length P;simp only [List.length_map,List.length_append,List.length_cons] at M;omega
  have cols:List.ofFn (fun j:Fin L.length=>(L.get j).1)=L.map Prod.fst:=List.ofFn_getElem_eq_map L Prod.fst
  have all:h₁::h₂::pre++l=μ.transpose.rowLens:=by rw [←lead];exact List.take_append_drop ..
  change layout (Fin.cases (deleted r l) (fun j:Fin L.length=>(L.get j).1+addedReserve j.val))=μ
  rw [front_layout _ _ length,cols,P,←original_columns μ,←all]
  apply eq_of_rows;intro i
  by_cases odd:r%2=1
  · cases e:l with
    | nil=>simp [T,e,deleted,paritySkip,skipColumn,odd,restoreBottom,columnShape_rowLen,List.countP_cons,Nat.sub_add_cancel one,Nat.sub_add_cancel two]
    | cons h t=>simp [T,e,deleted,paritySkip,skipColumn,odd,restoreBottom,columnShape_rowLen,List.countP_cons,List.countP_append,Nat.sub_add_cancel one,Nat.sub_add_cancel two];omega
  · simp [T,deleted,paritySkip,skipColumn,odd,restoreBottom,columnShape_rowLen,List.countP_cons,List.countP_append,Nat.sub_add_cancel one,Nat.sub_add_cancel two]
#print axioms literal_target
#print axioms pile_short
end
end KiwiLean.S0047.ColumnLR

