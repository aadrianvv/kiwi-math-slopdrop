import KiwiLean.R404.Dec26DualFrame
import KiwiLean.R404.Dec26TwoWireTrim

/-! No boundary bypass: the augmented square has two separated blue
exterior wires and two separated red exterior wires. The red exterior
components each connect to the far added row, even when original ports
reach a corner. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.Frame
open Set RimRead
open scoped Classical
noncomputable section
variable (f:Frame)

def blue (U:Set Site):=((U∩f.room)∪f.ER)∪f.WL
def red (U:Set Site):=((Uᶜ∩f.room)∪f.TR)∪f.BL

theorem blue_sub (U:Set Site): f.blue U⊆f.big:=by
  intro z info
  obtain ⟨x,y⟩:=z
  obtain ⟨a,b,l,h,s,p,t,q,wide,tall,ls,sp,ph,lt',tq,qh⟩:=f
  simp only [blue,big,ER,WL,room,latticeAxisRectangle,mem_union,mem_inter_iff,mem_ofPred_eq] at info ⊢
  omega

theorem red_exact (U:Set Site): f.big∩(f.blue U)ᶜ=f.red U:=by
  ext ⟨x,y⟩
  obtain ⟨a,b,l,h,s,p,t,q,wide,tall,ls,sp,ph,lt',tq,qh⟩:=f
  simp only [blue,red,big,ER,WL,BL,TR,room,latticeAxisRectangle,mem_union,
    mem_inter_iff,mem_compl_iff,mem_ofPred_eq]
  by_cases u:(x,y)∈U <;> simp only [u,true_and,false_and,not_true_eq_false,not_false_eq_true,
    false_or] <;> omega

theorem blue_off : Disjoint f.WL f.ER := by
  apply disjoint_left.mpr
  rintro ⟨x,y⟩ l r
  have w:=f.wide
  obtain ⟨xl,_⟩:=l
  obtain ⟨xr,_⟩:=r
  change x=f.a-1 at xl
  change x=f.b+1 at xr
  omega

theorem blue_apart : ∀u∈f.WL,∀v∈f.ER,¬adjacent u v:=by
  rintro ⟨x,y⟩ ⟨hx,_⟩ ⟨X,Y⟩ ⟨hX,_⟩ edge
  have w:=f.wide
  change x=f.a-1 at hx
  change X=f.b+1 at hX
  have:= (enum_adjacent ..).mp edge
  omega

theorem red_off : Disjoint f.BL f.TR := by
  apply disjoint_left.mpr
  rintro ⟨x,y⟩ bb tt
  obtain ⟨a,b,l,h,s,p,t,q,wide,tall,ls,sp,ph,lt',tq,qh⟩:=f
  simp only [BL,TR,mem_ofPred_eq] at bb tt
  omega

theorem red_apart: ∀u∈f.BL,∀v∈f.TR,¬adjacent u v:=by
  rintro ⟨x,y⟩ bb ⟨X,Y⟩ tt edge
  obtain ⟨a,b,l,h,s,p,t,q,wide,tall,ls,sp,ph,lt',tq,qh⟩:=f
  simp only [BL,TR,mem_ofPred_eq] at bb tt
  have:= (enum_adjacent x y X Y).mp edge
  omega

private theorem column {V:Set Site}(x l h:ℤ)(ord:l ≤ h)
    (all:∀y,l ≤ y→y ≤ h→(x,y)∈V):Walk V (x,l) (x,h):=by
  apply (walk_integer_column (T:={x}) (mem_singleton x) (left_mem_Icc.mpr ord)
    (right_mem_Icc.mpr ord)).mono
  rintro ⟨X,y⟩ ⟨eq,a,b⟩
  change X=x at eq
  subst X
  exact all y a b

theorem bottom_extends (z:Site)(inc:z∈f.BL):
    ∃v:Site,v.2=f.l-1 ∧ Walk f.BL v z:=by
  obtain ⟨x,y⟩:=z
  refine ⟨(x,f.l-1),rfl,?_⟩
  obtain ⟨a,b,l,h,s,p,t,q,wide,tall,ls,sp,ph,lt',tq,qh⟩:=f
  simp only [BL,mem_ofPred_eq] at inc
  dsimp only at *
  apply column _ _ _ (by omega)
  intro j u v
  simp only [BL,mem_ofPred_eq]
  omega

theorem top_extends (z:Site)(inc:z∈f.TR):
    ∃v:Site,v.2=f.h+1 ∧ Walk f.TR z v:=by
  obtain ⟨x,y⟩:=z
  refine ⟨(x,f.h+1),rfl,?_⟩
  obtain ⟨a,b,l,h,s,p,t,q,wide,tall,ls,sp,ph,lt',tq,qh⟩:=f
  simp only [TR,mem_ofPred_eq] at inc
  dsimp only at *
  apply column _ _ _ (by omega)
  intro j u v
  simp only [TR,mem_ofPred_eq]
  omega

theorem west_exact {U:Set Site}{z:Site}(face:z.1=f.a-1)(site:z∈f.blue U):z∈f.WL:=by
  obtain ⟨a,b,l,h,s,p,t,q,wide,tall,ls,sp,ph,lt',tq,qh⟩:=f
  simp only [blue,WL,ER,room,latticeAxisRectangle,mem_union,mem_inter_iff,mem_ofPred_eq] at site ⊢
  dsimp only at face
  omega
theorem east_exact {U:Set Site}{z:Site}(face:z.1=f.b+1)(site:z∈f.blue U):z∈f.ER:=by
  obtain ⟨a,b,l,h,s,p,t,q,wide,tall,ls,sp,ph,lt',tq,qh⟩:=f
  simp only [blue,WL,ER,room,latticeAxisRectangle,mem_union,mem_inter_iff,mem_ofPred_eq] at site ⊢
  dsimp only at face
  omega
theorem bottom_exact {U:Set Site}{z:Site}(face:z.2=f.l-1)(site:z∈f.red U):z∈f.BL:=by
  obtain ⟨a,b,l,h,s,p,t,q,wide,tall,ls,sp,ph,lt',tq,qh⟩:=f
  simp only [red,TR,BL,room,latticeAxisRectangle,mem_union,mem_inter_iff,mem_ofPred_eq] at site ⊢
  dsimp only at face
  omega
theorem top_exact {U:Set Site}{z:Site}(face:z.2=f.h+1)(site:z∈f.red U):z∈f.TR:=by
  obtain ⟨a,b,l,h,s,p,t,q,wide,tall,ls,sp,ph,lt',tq,qh⟩:=f
  simp only [red,TR,BL,room,latticeAxisRectangle,mem_union,mem_inter_iff,mem_ofPred_eq] at site ⊢
  dsimp only at face
  omega

#print axioms red_exact
#print axioms red_apart
#print axioms bottom_extends
#print axioms top_extends
end
end KiwiLean.R404.Triangular.Drive.BankDual.Frame
