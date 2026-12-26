import KiwiLean.R404.Dec26DualFrame
/-! Explicit original-color ports at an axial corner. Horizontal and
vertical lattice directions are not reflected individually: the
north and south exterior rows have opposite half-open index conventions. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual
open Set RimRead
open scoped Classical
noncomputable section

structure Corner where
  a:ℤ
  b:ℤ
  l:ℤ
  h:ℤ
  s:ℤ
  p:ℤ
  t:ℤ
  q:ℤ
  wide:a<b
  tall:l<h
  ls:l≤s
  sp:s<p
  ph:p≤h
  at':a≤t
  tq:t<q
  qb:q≤b

namespace Corner
variable (f:Corner)

def room:=latticeAxisRectangle f.a f.b f.l f.h
def bottom (upper:Bool):ℤ:=if upper then f.l-1 else f.l-2
def top (upper:Bool):ℤ:=if upper then f.h+2 else f.h+1
def large (upper:Bool):=latticeAxisRectangle (f.a-1) (f.b+1) (f.bottom upper) (f.top upper)
def west:Set Site:={z|z.1=f.a ∧ f.s≤z.2 ∧ z.2≤f.p}
def side (upper:Bool):Set Site:={z|z.2=(if upper then f.h else f.l) ∧ f.t≤z.1 ∧ z.1≤f.q}
def shortArc (upper:Bool):Set Site:=if upper then
  {z|z.1=f.a ∧ f.p≤z.2 ∨ z.2=f.h ∧ z.1≤f.t} else
  {z|z.1=f.a ∧ z.2≤f.s ∨ z.2=f.l ∧ z.1≤f.t}
def longArc (upper:Bool):Set Site:=if upper then
  {z|z.1=f.b ∨ z.2=f.l ∨ z.1=f.a ∧ z.2≤f.s ∨ z.2=f.h ∧ f.q≤z.1} else
  {z|z.1=f.b ∨ z.2=f.h ∨ z.1=f.a ∧ f.p≤z.2 ∨ z.2=f.l ∧ f.q≤z.1}

def W:Set Site:={z|z.1=f.a-1 ∧ f.s<z.2 ∧ z.2≤f.p}
def E (upper:Bool):Set Site:=if upper then
  {z|z.2=f.h+1 ∧ f.t≤z.1 ∧ z.1<f.q ∨ z.2=f.h+2 ∧ f.t≤z.1 ∧ z.1≤f.b+1} else
  {z|z.2=f.l-1 ∧ f.t<z.1 ∧ z.1≤f.q ∨ z.2=f.l-2 ∧ f.t<z.1 ∧ z.1≤f.b+1}
def K (upper:Bool):Set Site:=if upper then
  {z|z.1=f.a-1 ∧ f.p<z.2 ∧ z.2≤f.h ∨ (z.2=f.h+1 ∨ z.2=f.h+2) ∧ f.a-1≤z.1 ∧ z.1<f.t} else
  {z|z.1=f.a-1 ∧ f.l≤z.2 ∧ z.2≤f.s ∨ (z.2=f.l-1 ∨ z.2=f.l-2) ∧ f.a-1≤z.1 ∧ z.1≤f.t}
def O (upper:Bool):Set Site:=if upper then
  {z|z.2=f.l-1 ∧ f.a-1≤z.1 ∧ z.1≤f.b+1 ∨ z.1=f.b+1 ∧ f.l≤z.2 ∧ z.2≤f.h ∨
     z.1=f.a-1 ∧ f.l≤z.2 ∧ z.2≤f.s ∨ z.2=f.h+1 ∧ f.q≤z.1 ∧ z.1≤f.b+1} else
  {z|z.2=f.h+1 ∧ f.a-1≤z.1 ∧ z.1≤f.b+1 ∨ z.1=f.b+1 ∧ f.l≤z.2 ∧ z.2≤f.h ∨
     z.1=f.a-1 ∧ f.p<z.2 ∧ z.2≤f.h ∨ z.2=f.l-1 ∧ f.q<z.1 ∧ z.1≤f.b+1}
def blue (upper:Bool)(U:Set Site):=((U∩f.room)∪f.E upper)∪f.W
def red (upper:Bool)(U:Set Site):=((Uᶜ∩f.room)∪f.O upper)∪f.K upper

theorem shores (upper:Bool)(z:Site)(inc:z∈f.room):
    (z∈shore f.W ↔ z∈f.west) ∧
    (z∈shore (f.E upper) ↔ z∈f.side upper) ∧
    (z∈shore (f.K upper) ↔ z∈f.shortArc upper) ∧
    (z∈shore (f.O upper) ↔ z∈f.longArc upper):=by
  obtain ⟨x,y⟩:=z
  change f.a≤x ∧ x≤f.b ∧ f.l≤y ∧ y≤f.h at inc
  have sp:=f.sp;have tq:=f.tq;have wide:=f.wide;have ls:=f.ls;have qb:=f.qb
  have ph:=f.ph;have at':=f.at';have tall:=f.tall
  cases upper <;>simp only [Frame.shore_six,W,E,K,O,west,side,shortArc,longArc,mem_ofPred_eq,
    Bool.false_eq_true,ite_true,ite_false]
  all_goals refine ⟨?_,?_,?_,?_⟩ <;>omega

#print axioms shores
end Corner
end
end KiwiLean.R404.Triangular.Drive.BankDual
