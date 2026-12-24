import KiwiLean.S0047.CriticalHookYoungCorners

/-! The diagonal part of Young branching.  The extra addable box is the cell
extending the top row; an addable box in any other row corresponds bijectively
to a removable box in the immediately preceding row. -/
namespace KiwiLean.S0047.CriticalHook.YoungGraph
noncomputable section
open scoped Classical

def RemRow (p:YoungDiagram) := {i:ℕ // p.rowLen (i+1)<p.rowLen i}
def AddRow (p:YoungDiagram) := {i:ℕ // i=0 ∨ p.rowLen i<p.rowLen (i-1)}

lemma removable_iff (p:YoungDiagram) (i j:ℕ) :
  ((i,j)∈p ∧ ∀y:Cell,y∈p→(i,j)≤y→y=(i,j)) ↔ p.rowLen i=j+1 ∧ p.rowLen (i+1)≤j := by
  constructor
  · intro ⟨hit,maximal⟩
    have low:=YoungDiagram.mem_iff_lt_rowLen.mp hit
    have noRight : ¬ j+1<p.rowLen i := by
      intro h;have e:=maximal (i,j+1) (YoungDiagram.mem_iff_lt_rowLen.mpr h) ⟨le_rfl,by omega⟩
      have c:=congrArg Prod.snd e;change j+1=j at c;omega
    have noBelow : ¬ j<p.rowLen (i+1) := by
      intro h;have e:=maximal (i+1,j) (YoungDiagram.mem_iff_lt_rowLen.mpr h) ⟨by omega,le_rfl⟩
      have c:=congrArg Prod.fst e;change i+1=i at c;omega
    omega
  · rintro ⟨w,tail⟩
    refine ⟨YoungDiagram.mem_iff_lt_rowLen.mpr (by omega),?_⟩
    rintro ⟨u,v⟩ hv ⟨hi,hj⟩
    have hb:=YoungDiagram.mem_iff_lt_rowLen.mp hv
    have ui:u=i:=by
      by_contra hn
      have := p.rowLen_anti (i+1) u (by omega)
      omega
    subst u
    exact Prod.ext rfl (by omega)

lemma addable_iff (p:YoungDiagram) (i j:ℕ) :
  ((i,j)∉p ∧ ∀y:Cell,y≤(i,j)→y≠(i,j)→y∈p) ↔
       j=p.rowLen i ∧ (i=0 ∨ p.rowLen i<p.rowLen (i-1)) := by
  constructor
  · intro ⟨off,all⟩
    have lo:p.rowLen i≤j := by
      by_contra! h;exact off (YoungDiagram.mem_iff_lt_rowLen.mpr h)
    have jj:j=p.rowLen i := by
      by_contra ne
      have y:=all (i,p.rowLen i) ⟨le_rfl,lo⟩ (fun e=>ne (congrArg Prod.snd e).symm)
      exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp y)
    refine ⟨jj,?_⟩
    by_cases zero:i=0
    · exact Or.inl zero
    · right
      have y:=all (i-1,j) ⟨by omega,le_rfl⟩ (fun e=>by have x:=congrArg Prod.fst e;change i-1=i at x;omega)
      simpa only [jj] using YoungDiagram.mem_iff_lt_rowLen.mp y
  · rintro ⟨rfl',hh⟩
    refine ⟨fun h=>by have := YoungDiagram.mem_iff_lt_rowLen.mp h;omega,?_⟩
    rintro ⟨u,v⟩ ⟨ui,vj⟩ ne
    apply YoungDiagram.mem_iff_lt_rowLen.mpr
    by_cases eq:u=i
    · subst u; have vn:v≠j:=fun ev=>ne (Prod.ext rfl ev);omega
    · have l : u ≤ i - 1 := by omega
      have wh:=p.rowLen_anti u (i-1) l
      rcases hh with z|lt <;> omega

def remRowEquiv (p:YoungDiagram) : RemRow p ≃ Removable p where
  toFun x:= ⟨(x.val,p.rowLen x.val-1), (removable_iff _ _ _).mpr (by have:=x.property;omega)⟩
  invFun y:=⟨y.val.1,by
    obtain ⟨w,h⟩:=(removable_iff p y.val.1 y.val.2).mp y.property
    omega⟩
  left_inv _:=rfl
  right_inv y:=by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rfl
    have h:=((removable_iff p y.val.1 y.val.2).mp y.property).1
    change p.rowLen y.val.1-1=y.val.2
    omega

def addRowEquiv (p:YoungDiagram) : AddRow p ≃ Addable p where
  toFun x:= ⟨(x.val,p.rowLen x.val),(addable_iff _ _ _).mpr ⟨rfl,x.property⟩⟩
  invFun y:= ⟨y.val.1,((addable_iff p y.val.1 y.val.2).mp y.property).2⟩
  left_inv _:=rfl
  right_inv y:=Subtype.ext (Prod.ext rfl ((addable_iff p y.val.1 y.val.2).mp y.property).1.symm)

def ofRemOption (p:YoungDiagram) : Option (RemRow p) → AddRow p
  | none=>⟨0,Or.inl rfl⟩
  | some x=>⟨x.val+1,Or.inr (by simpa using x.property)⟩

def toRemOption (p:YoungDiagram) : AddRow p → Option (RemRow p)
  | ⟨0,_⟩=>none
  | ⟨k+1,h⟩=>some ⟨k,by simpa using h⟩

def optionalRow (p:YoungDiagram) : AddRow p ≃ Option (RemRow p) where
  toFun:=toRemOption p
  invFun:=ofRemOption p
  left_inv x:=by rcases x with ⟨_|k,_⟩ <;> rfl
  right_inv x:=by cases x <;> rfl

def diagonalDiamond (p:YoungDiagram) : Above p p ≃ Option (Below p p) :=
  (((addedEquiv p).symm.trans (addRowEquiv p).symm).trans (optionalRow p)).trans
    (Equiv.optionCongr ((remRowEquiv p).trans (removedEquiv p)))

#print axioms diagonalDiamond
end
end KiwiLean.S0047.CriticalHook.YoungGraph
