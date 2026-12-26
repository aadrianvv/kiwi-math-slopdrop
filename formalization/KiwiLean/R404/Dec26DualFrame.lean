import KiwiLean.R404.RingWiredExterior
import KiwiLean.R404.TriangularRectangleWalkTrim

/-! Exact one-site shell used to dualize a boundary color. There is no
rounding in these assertions. A port of ONE lattice step has one outer
wire vertex and two interior neighbors; ports of zero length are not claimed. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual
open Set RimRead
open scoped Classical
noncomputable section

structure Frame where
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
  ls:l ≤ s
  sp:s<p
  ph:p ≤ h
  lt':l ≤ t
  tq:t<q
  qh:q ≤ h

namespace Frame
variable (f:Frame)

def room:=latticeAxisRectangle f.a f.b f.l f.h
def big:=latticeAxisRectangle (f.a-1) (f.b+1) (f.l-1) (f.h+1)
def west:Set Site:={z|z.1=f.a ∧ f.s ≤ z.2 ∧ z.2 ≤ f.p}
def east:Set Site:={z|z.1=f.b ∧ f.t ≤ z.2 ∧ z.2 ≤ f.q}
def WL:Set Site:={z|z.1=f.a-1 ∧ f.s<z.2 ∧ z.2 ≤ f.p}
def ER:Set Site:={z|z.1=f.b+1 ∧ f.t ≤ z.2 ∧ z.2<f.q}
def bottom:Set Site:={z|z.2=f.l ∨ z.1=f.a ∧ z.2 ≤ f.s ∨ z.1=f.b ∧ z.2 ≤ f.t}
def top:Set Site:={z|z.2=f.h ∨ z.1=f.a ∧ f.p ≤ z.2 ∨ z.1=f.b ∧ f.q ≤ z.2}
def BL:Set Site:={z|z.2=f.l-1 ∧ f.a-1 ≤ z.1 ∧ z.1 ≤ f.b+1 ∨
  z.1=f.a-1 ∧ f.l ≤ z.2 ∧ z.2 ≤ f.s ∨ z.1=f.b+1 ∧ f.l ≤ z.2 ∧ z.2<f.t}
def TR:Set Site:={z|z.2=f.h+1 ∧ f.a-1 ≤ z.1 ∧ z.1 ≤ f.b+1 ∨
  z.1=f.a-1 ∧ f.p<z.2 ∧ z.2 ≤ f.h ∨ z.1=f.b+1 ∧ f.q ≤ z.2 ∧ z.2 ≤ f.h}

theorem enum_adjacent (x y X Y:ℤ): adjacent (x,y) (X,Y) ↔
    (X=x+1 ∧ Y=y) ∨ (X=x-1 ∧ Y=y) ∨ (X=x ∧ Y=y+1) ∨
    (X=x ∧ Y=y-1) ∨ (X=x+1 ∧ Y=y-1) ∨ (X=x-1 ∧ Y=y+1) := by
  change (|X-x|=1 ∧ Y=y ∨ X=x ∧ |Y-y|=1 ∨ X+Y=x+y ∧ |X-x|=1) ↔ _
  rw [abs_eq (by norm_num:0 ≤ (1:ℤ)), abs_eq (by norm_num:0 ≤ (1:ℤ))]
  omega

theorem shore_six (x y:ℤ)(S:Set Site): (x,y)∈shore S ↔
    (x+1,y)∈S ∨ (x-1,y)∈S ∨ (x,y+1)∈S ∨ (x,y-1)∈S ∨
    (x+1,y-1)∈S ∨ (x-1,y+1)∈S := by
  constructor
  · rintro ⟨⟨X,Y⟩,s,e⟩
    rcases (enum_adjacent x y X Y).mp e with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
  intro hit
  rcases hit with s|s|s|s|s|s <;> refine ⟨_,s,(enum_adjacent ..).mpr ?_⟩ <;> tauto

theorem west_shore (z:Site)(inside:z∈f.room): z∈shore f.WL ↔ z∈f.west := by
  obtain ⟨x,y⟩:=z
  change f.a ≤ x ∧ x ≤ f.b ∧ f.l ≤ y ∧ y ≤ f.h at inside
  rw [shore_six]
  simp only [WL,west,mem_ofPred_eq]
  have := f.sp
  omega
theorem east_shore (z:Site)(inside:z∈f.room): z∈shore f.ER ↔ z∈f.east := by
  obtain ⟨x,y⟩:=z
  change f.a ≤ x ∧ x ≤ f.b ∧ f.l ≤ y ∧ y ≤ f.h at inside
  rw [shore_six]
  simp only [ER,east,mem_ofPred_eq]
  have := f.tq
  omega
theorem bottom_shore (z:Site)(inside:z∈f.room): z∈shore f.BL ↔ z∈f.bottom := by
  obtain ⟨x,y⟩:=z
  change f.a ≤ x ∧ x ≤ f.b ∧ f.l ≤ y ∧ y ≤ f.h at inside
  rw [shore_six]
  simp only [BL,bottom,mem_ofPred_eq]
  have := f.ls
  have := f.lt'
  omega
theorem top_shore (z:Site)(inside:z∈f.room): z∈shore f.TR ↔ z∈f.top := by
  obtain ⟨x,y⟩:=z
  change f.a ≤ x ∧ x ≤ f.b ∧ f.l ≤ y ∧ y ≤ f.h at inside
  rw [shore_six]
  simp only [TR,top,mem_ofPred_eq]
  have := f.ph
  have := f.qh
  omega

#print axioms west_shore
#print axioms east_shore
#print axioms bottom_shore
#print axioms top_shore
end Frame
end
end KiwiLean.R404.Triangular.Drive.BankDual
