import KiwiLean.S0047.EnlargedHallPhysicalColumns
/-! Restoring the two geometric reservations and the skipped column on one
common set of indices, without re-sorting the short and staircase loads
separately. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ShortTail.Greedy Shape Finset

lemma leading_zero {w:ℕ} (a:Fin w→ℕ):layout (Fin.cases 0 a)=layout a:=by
  apply eq_of_rows;intro i
  simp [layout,List.ofFn_succ,columnShape_rowLen]

lemma front_layout {w:ℕ} (a:Fin w→ℕ) (z:ℕ) (len:2≤w):
  layout (Fin.cases z (fun j=>a j+addedReserve j.val))=columnShape (restoreBottom z (List.ofFn a)):=by
  obtain ⟨t,rfl⟩:∃t,w=t+2:=⟨w-2,by omega⟩
  apply eq_of_rows;intro i
  simp only [layout,List.ofFn_succ,Fin.cases_zero,Fin.cases_succ,Fin.val_zero,Fin.val_succ,addedReserve,
    restoreBottom,ite_true,reduceIte,Nat.reduceEqDiff,columnShape_rowLen,List.countP_cons,decide_eq_true_eq]
  simp
  omega

lemma separated_layout {w:ℕ} (a b:Fin w→ℕ) (dis:∀j,a j=0∨b j=0):
    layout (fun i=>a i+b i)=hAdd (layout a) (layout b):=by
  rw [←joint_out,←joint_left a b,←joint_right a b]
  apply split_disjoint_list;intro v hv
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hv;exact dis i

theorem packed_initial_layout {d z o:ℕ} (L:List (ℕ×ℕ)) (H:Fin L.length→Finset (Fin d))
    (len:2≤L.length) (sat:∀i∈occupied L,(H i).card=residual L i) (first:∀i:Fin L.length,i.val<2→(L.get i).2=0):
    layout (bottomReal z o L H)=hAdd (columnShape (restoreBottom (z-o) (dummyLoads L H))) (columnShape (L.map Prod.snd)):=by
  let A:=fun i:Fin L.length=>residual L i-(H i).card
  let x:Fin (L.length+1)→ℕ:=Fin.cases (z-o) fun j=>A j+addedReserve j.val
  let y:Fin (L.length+1)→ℕ:=Fin.cases 0 fun j=>(L.get j).2
  have E:bottomReal z o L H=(fun j=>x j+y j):=by
    funext j;refine Fin.cases ?_ (fun _=>rfl) j
    simp [bottomReal,x,y]
  have sep (j:Fin (L.length+1)): x j=0∨y j=0:=by
    refine Fin.cases (Or.inr rfl) (fun i=>?_) j
    by_cases q:(L.get i).2=0
    · exact Or.inr q
    · have h : (2:ℕ) ≤ i.val := Nat.le_of_not_gt (fun b=>q (first i b))
      have occ:i∈occupied L:=by simpa [occupied] using q
      have B:addedReserve i.val=0:=by unfold addedReserve;split_ifs <;>omega
      exact Or.inl (by change residual L i-(H i).card+addedReserve i.val=0;rw [sat i occ,B];omega)
  have ys:layout y=columnShape (L.map Prod.snd):=by
    rw [show y=Fin.cases 0 (fun j:Fin L.length=>(L.get j).2) by rfl,leading_zero,layout]
    exact congrArg columnShape (List.ofFn_getElem_eq_map L Prod.snd)
  rw [E,separated_layout x y sep,ys]
  exact congrArg (fun T=>hAdd T (columnShape (L.map Prod.snd))) (front_layout A (z-o) len)
#print axioms packed_initial_layout
end
end KiwiLean.S0047.ColumnLR
