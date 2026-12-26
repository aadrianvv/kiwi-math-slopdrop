import KiwiLean.R404.Dec26CornerGeometry
import KiwiLean.R404.TriangularContourBoxes

/-! The two nontrivial exterior branches at a corner turn along unit
hex edges. No access to an arbitrary extra color on an artificial cap. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.Corner
open Set RimRead
open scoped Classical
noncomputable section
variable (f:Corner)

private theorem row {V:Set Site}(l h y:ℤ)(ord:l≤h)
    (all:∀x,l≤x→x≤h→(x,y)∈V):Walk V (l,y) (h,y):=by
  apply (walk_integer_row (T:={y}) (mem_singleton y) (left_mem_Icc.mpr ord)
    (right_mem_Icc.mpr ord)).mono
  rintro ⟨x,Y⟩ ⟨⟨a,b⟩,eq⟩
  change Y=y at eq
  subst Y
  exact all x a b

private theorem column {V:Set Site}(x l h:ℤ)(ord:l≤h)
    (all:∀y,l≤y→y≤h→(x,y)∈V):Walk V (x,l) (x,h):=by
  apply (walk_integer_column (T:={x}) (mem_singleton x) (left_mem_Icc.mpr ord)
    (right_mem_Icc.mpr ord)).mono
  rintro ⟨X,y⟩ ⟨eq,a,b⟩
  change X=x at eq
  subst X
  exact all y a b

theorem E_reaches (u:Bool)(z:Site)(inc:z∈f.E u):
    ∃v:Site,v.1=f.b+1 ∧ Walk (f.E u) z v:=by
  obtain ⟨x,y⟩:=z
  obtain ⟨a,b,l,h,s,p,t,q,wide,tall,ls,sp,ph,at',tq,qb⟩:=f
  cases u
  · have H:t<x ∧ x≤b+1 ∧ (y=l-1 ∨ y=l-2):=by
      simp only [E,Bool.false_eq_true,ite_false,mem_ofPred_eq] at inc
      omega
    have r:Walk _ (x,l-2) (b+1,l-2):=row _ _ _ H.2.1
      (fun X xX Xb=>show (X,l-2)∈E ⟨a,b,l,h,s,p,t,q,wide,tall,ls,sp,ph,at',tq,qb⟩ false from Or.inr ⟨rfl,H.1.trans_le xX,Xb⟩)
    rcases H.2.2 with rfl|rfl
    · exact ⟨_,rfl,((Walk.refl inc).tail ((Frame.enum_adjacent ..).mpr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨rfl,by omega⟩))))) r.1).trans r⟩
    exact ⟨_,rfl,r⟩
  have H:t≤x ∧ x≤b+1 ∧ (y=h+1 ∨ y=h+2):=by
    simp only [E,ite_true,mem_ofPred_eq] at inc
    omega
  have r:Walk _ (x,h+2) (b+1,h+2):=row _ _ _ H.2.1
    (fun X xX Xb=>show (X,h+2)∈E ⟨a,b,l,h,s,p,t,q,wide,tall,ls,sp,ph,at',tq,qb⟩ true from Or.inr ⟨rfl,H.1.trans xX,Xb⟩)
  rcases H.2.2 with rfl|rfl
  · exact ⟨_,rfl,((Walk.refl inc).tail ((Frame.enum_adjacent ..).mpr (Or.inr (Or.inr
      (Or.inl ⟨rfl,by omega⟩)))) r.1).trans r⟩
  exact ⟨_,rfl,r⟩

theorem K_reaches (u:Bool)(z:Site)(inc:z∈f.K u):
    ∃v:Site,v.2=f.kFace u ∧ Walk (f.K u) v z:=by
  obtain ⟨x,y⟩:=z
  refine ⟨(x,f.kFace u),rfl,?_⟩
  obtain ⟨a,b,l,h,s,p,t,q,wide,tall,ls,sp,ph,at',tq,qb⟩:=f
  cases u
  · simp only [kFace,bottom,Bool.false_eq_true,ite_false]
    simp only [K,Bool.false_eq_true,ite_false,mem_ofPred_eq] at inc
    apply column _ _ _ (by omega)
    intro Y hd hu
    simp only [K,Bool.false_eq_true,ite_false,mem_ofPred_eq]
    omega
  simp only [kFace,top,ite_true]
  simp only [K,ite_true,mem_ofPred_eq] at inc
  apply Walk.symm
  apply column _ _ _ (by omega)
  intro Y hd hu
  simp only [K,ite_true,mem_ofPred_eq]
  omega

theorem O_reaches (u:Bool)(z:Site)(inc:z∈f.O u):
    ∃v:Site,v.2=f.oFace u ∧ Walk (f.O u) z v:=by
  obtain ⟨x,y⟩:=z
  obtain ⟨a,b,l,h,s,p,t,q,wide,tall,ls,sp,ph,at',tq,qb⟩:=f
  cases u
  · by_cases bot:y=l-1
    · subst y
      have X:q<x ∧ x≤b+1:=by
        simp only [O,Bool.false_eq_true,ite_false,mem_ofPred_eq] at inc
        omega
      have r:Walk _ (x,l-1) (b+1,l-1):=row _ _ _ X.2
        (fun Y hu hv=>show (Y,l-1)∈O ⟨a,b,l,h,s,p,t,q,wide,tall,ls,sp,ph,at',tq,qb⟩ false from Or.inr (Or.inr (Or.inr ⟨rfl,X.1.trans_le hu,hv⟩)))
      refine ⟨(b+1,h+1),rfl,r.trans ?_⟩
      apply column _ _ _ (by omega)
      intro Y h1 h2
      simp only [O,Bool.false_eq_true,ite_false,mem_ofPred_eq]
      simp only [true_and]
      omega
    refine ⟨(x,h+1),rfl,?_⟩
    simp only [O,Bool.false_eq_true,ite_false,mem_ofPred_eq] at inc
    apply column _ _ _ (by omega)
    intro Y h1 h2
    simp only [O,Bool.false_eq_true,ite_false,mem_ofPred_eq]
    omega
  by_cases top:y=h+1
  · subst y
    have X:q≤x ∧ x≤b+1:=by
      simp only [O,ite_true,mem_ofPred_eq] at inc
      omega
    have r:Walk _ (x,h+1) (b+1,h+1):=row _ _ _ X.2
      (fun Y hu hv=>show (Y,h+1)∈O ⟨a,b,l,h,s,p,t,q,wide,tall,ls,sp,ph,at',tq,qb⟩ true from Or.inr (Or.inr (Or.inr ⟨rfl,X.1.trans hu,hv⟩)))
    refine ⟨(b+1,l-1),rfl,r.trans (Walk.symm ?_)⟩
    apply column _ _ _ (by omega)
    intro Y h1 h2
    simp only [O,ite_true,mem_ofPred_eq]
    simp only [true_and]
    omega
  refine ⟨(x,l-1),rfl,Walk.symm ?_⟩
  simp only [O,ite_true,mem_ofPred_eq] at inc
  apply column _ _ _ (by omega)
  intro Y h1 h2
  simp only [O,ite_true,mem_ofPred_eq]
  omega

#print axioms E_reaches
#print axioms K_reaches
#print axioms O_reaches
end
end KiwiLean.R404.Triangular.Drive.BankDual.Corner

