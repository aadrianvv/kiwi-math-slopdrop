import KiwiLean.R404.Dec26CornerPorts
/-! An actual one-sided two-row exterior at a rhombus corner. The two
acute/obtuse cases use different horizontal half-open conventions.
The original site field is untouched. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.Corner
open Set RimRead
open scoped Classical
noncomputable section
variable (f:Corner)

theorem blue_off (u:Bool):Disjoint f.W (f.E u):=by
  apply disjoint_left.mpr
  rintro ⟨x,y⟩ h1 h2
  have:=f.at'
  cases u <;>simp only [W,E,mem_ofPred_eq,Bool.false_eq_true,ite_true,ite_false] at h1 h2 <;>omega

theorem blue_apart (u:Bool):∀x∈f.W,∀y∈f.E u,¬adjacent x y:=by
  rintro ⟨x,y⟩ h1 ⟨X,Y⟩ h2 e
  have ew:=(Frame.enum_adjacent x y X Y).mp e
  have at':=f.at';have ph:=f.ph;have ls:=f.ls
  cases u <;>simp only [W,E,mem_ofPred_eq,Bool.false_eq_true,ite_true,ite_false] at h1 h2 <;>omega

theorem red_off (u:Bool):Disjoint (f.K u) (f.O u):=by
  apply disjoint_left.mpr
  rintro ⟨x,y⟩ h1 h2
  obtain ⟨a,b,l,h,s,p,t,q,wide,tall,ls,sp,ph,at',tq,qb⟩:=f
  cases u <;>simp only [K,O,mem_ofPred_eq,Bool.false_eq_true,ite_true,ite_false] at h1 h2 <;>omega

theorem red_apart (u:Bool):∀x∈f.K u,∀y∈f.O u,¬adjacent x y:=by
  rintro ⟨x,y⟩ h1 ⟨X,Y⟩ h2 e
  have ew:=(Frame.enum_adjacent x y X Y).mp e
  obtain ⟨a,b,l,h,s,p,t,q,wide,tall,ls,sp,ph,at',tq,qb⟩:=f
  cases u <;>simp only [K,O,mem_ofPred_eq,Bool.false_eq_true,ite_true,ite_false] at h1 h2 <;>omega

theorem blue_sub (u:Bool)(U:Set Site):f.blue u U⊆f.large u:=by
  rintro ⟨x,y⟩ inc
  obtain ⟨a,b,l,h,s,p,t,q,wide,tall,ls,sp,ph,at',tq,qb⟩:=f
  cases u <;>simp only [blue,E,W,large,top,bottom,room,latticeAxisRectangle,mem_union,mem_inter_iff,
    mem_ofPred_eq,Bool.false_eq_true,ite_true,ite_false] at inc ⊢ <;>omega

theorem red_exact (u:Bool)(U:Set Site):f.large u∩(f.blue u U)ᶜ=f.red u U:=by
  ext ⟨x,y⟩
  obtain ⟨a,b,l,h,s,p,t,q,wide,tall,ls,sp,ph,at',tq,qb⟩:=f
  cases u <;>simp only [blue,red,E,W,K,O,large,top,bottom,room,latticeAxisRectangle,
    mem_union,mem_inter_iff,mem_compl_iff,mem_ofPred_eq,Bool.false_eq_true,ite_true,ite_false]
  all_goals by_cases col:(x,y)∈U <;>simp only [col,true_and,false_and,not_true_eq_false,not_false_eq_true,
    false_or] <;>omega

def kFace (f:Corner)(u:Bool):ℤ:=if u then f.top u else f.bottom u
def oFace (f:Corner)(u:Bool):ℤ:=if u then f.bottom u else f.top u

theorem exact_faces (u:Bool)(U:Set Site):
    (∀z:Site,z.1=f.a-1→z∈f.blue u U→z∈f.W) ∧
    (∀z:Site,z.1=f.b+1→z∈f.blue u U→z∈f.E u) ∧
    (∀z:Site,z.2=f.kFace u→z∈f.red u U→z∈f.K u) ∧
    (∀z:Site,z.2=f.oFace u→z∈f.red u U→z∈f.O u):=by
  obtain ⟨a,b,l,h,s,p,t,q,wide,tall,ls,sp,ph,at',tq,qb⟩:=f
  cases u <;>refine ⟨?_,?_,?_,?_⟩ <;>rintro ⟨x,y⟩ side inc
  all_goals simp only [blue,red,E,W,K,O,top,bottom,room,kFace,oFace,latticeAxisRectangle,
    mem_union,mem_inter_iff,mem_ofPred_eq,Bool.false_eq_true,ite_true,ite_false] at side inc ⊢
  all_goals omega

#print axioms red_apart
#print axioms red_exact
#print axioms exact_faces
end
end KiwiLean.R404.Triangular.Drive.BankDual.Corner

