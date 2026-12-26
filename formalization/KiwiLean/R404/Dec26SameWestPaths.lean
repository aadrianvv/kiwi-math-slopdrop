import KiwiLean.R404.Dec26SameWestGeometry
import KiwiLean.R404.TriangularContourBoxes

/-! Every exterior wire end reaches the required far rectangle side,
with no false connections along that side. The two sides belonging
to each color are opposite after the extra column is added. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SameWest
open Set RimRead
open scoped Classical
noncomputable section
variable (f:Frame)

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

theorem lo_reaches (z:Site)(inc:z∈lo f):∃v:Site,v.2=f.l-1 ∧ Walk (lo f) v z:=by
  obtain ⟨x,y⟩:=z
  have ls:=f.ls
  have low:f.l-1≤y ∧ y≤f.p:=by
    simp only [lo,mem_ofPred_eq] at inc
    omega
  have path:Walk (lo f) (f.a-2,f.l-1) (f.a-2,y):=
    column _ _ _ low.1 (fun _ a b=>Or.inr ⟨rfl,a,b.trans low.2⟩)
  refine ⟨(f.a-2,f.l-1),rfl,?_⟩
  rcases inc with ⟨rfl,sy,py⟩|⟨rfl,ly,py⟩
  · exact path.tail ((Frame.enum_adjacent ..).mpr (Or.inl ⟨by omega,rfl⟩))
      (Or.inl ⟨rfl,sy,py⟩)
  exact path

theorem hi_reaches (z:Site)(inc:z∈hi f):∃v:Site,v.2=f.h+1 ∧ Walk (hi f) z v:=by
  obtain ⟨x,y⟩:=z
  have qh:=f.qh
  have high:f.t<y ∧ y≤f.h+1:=by
    simp only [hi,mem_ofPred_eq] at inc
    omega
  have path:Walk (hi f) (f.a-2,y) (f.a-2,f.h+1):=
    column _ _ _ high.2 (fun _ a b=>Or.inr ⟨rfl,high.1.trans_le a,b⟩)
  refine ⟨(f.a-2,f.h+1),rfl,?_⟩
  rcases inc with ⟨rfl,ty,qy⟩|⟨rfl,ty,hy⟩
  · exact (path.symm.tail ((Frame.enum_adjacent ..).mpr (Or.inl ⟨by omega,rfl⟩))
      (Or.inl ⟨rfl,ty,qy⟩)).symm
  exact path

theorem mid_reaches (z:Site)(inc:z∈mid f):∃v:Site,v.1=f.a-2 ∧ Walk (mid f) v z:=by
  obtain ⟨x,y⟩:=z
  obtain ⟨xs,py,ty⟩:=inc
  refine ⟨(f.a-2,y),rfl,?_⟩
  have e:(f.a-2,y)∈mid f:=⟨Or.inr rfl,py,ty⟩
  rcases xs with rfl|rfl
  · exact (Walk.refl e).tail ((Frame.enum_adjacent ..).mpr (Or.inl ⟨by omega,rfl⟩))
      ⟨Or.inl rfl,py,ty⟩
  exact Walk.refl e

theorem around_reaches (z:Site)(inc:z∈around f):∃v:Site,v.1=f.b+1 ∧ Walk (around f) z v:=by
  obtain ⟨x,y⟩:=z
  have w:=f.wide
  have w1:f.a-1≤f.b+1:=by omega
  have far (x y:ℤ)(ly:y=f.l-1 ∨ y=f.h+1)(ax:f.a-1≤x)(xb:x≤f.b+1):
      Walk (around f) (x,y) (f.b+1,y):=
    row _ _ _ xb (fun _ a b=>Or.inl ⟨ly,ax.trans a,b⟩)
  rcases inc with ⟨ly,ax,xb⟩|⟨rfl,yl,yh⟩|⟨rfl,ly,yh,low|high⟩
  · exact ⟨(f.b+1,y),rfl,far x y ly ax xb⟩
  · exact ⟨(f.b+1,y),rfl,Walk.refl (Or.inr (Or.inl ⟨rfl,yl,yh⟩))⟩
  · have c:Walk (around f) (f.a-1,f.l-1) (f.a-1,y):=by
      apply column _ _ _ (by omega)
      intro t l h
      by_cases v:t=f.l-1
      · exact Or.inl ⟨Or.inl v,le_rfl,w1⟩
      exact Or.inr (Or.inr ⟨rfl,by omega,h.trans yh,Or.inl (h.trans low)⟩)
    exact ⟨_,rfl,c.symm.trans (far _ _ (Or.inl rfl) le_rfl w1)⟩
  have c:Walk (around f) (f.a-1,y) (f.a-1,f.h+1):=by
    apply column _ _ _ (by omega)
    intro t l h
    by_cases v:t=f.h+1
    · exact Or.inl ⟨Or.inr v,le_rfl,w1⟩
    exact Or.inr (Or.inr ⟨rfl,ly.trans l,by omega,Or.inr (high.trans_le l)⟩)
  exact ⟨_,rfl,c.trans (far _ _ (Or.inr rfl) le_rfl w1)⟩

theorem exact_faces (U:Set Site)(gap:f.p<f.t):
    (∀z:Site,z.2=f.l-1→z∈blue f U→z∈lo f) ∧
    (∀z:Site,z.2=f.h+1→z∈blue f U→z∈hi f) ∧
    (∀z:Site,z.1=f.a-2→z∈red f U→z∈mid f) ∧
    (∀z:Site,z.1=f.b+1→z∈red f U→z∈around f):=by
  have ls:=f.ls;have qh:=f.qh;have w:=f.wide;have sp:=f.sp;have tq:=f.tq
  refine ⟨?_,?_,?_,?_⟩ <;>rintro ⟨x,y⟩ h inc
  all_goals simp only [blue,red,lo,hi,mid,around,Frame.room,latticeAxisRectangle,mem_union,
    mem_inter_iff,mem_ofPred_eq] at inc ⊢
  all_goals dsimp only at h
  all_goals omega

#print axioms lo_reaches
#print axioms around_reaches
#print axioms exact_faces
end
end KiwiLean.R404.Triangular.Drive.BankDual.SameWest

