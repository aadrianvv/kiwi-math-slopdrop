import KiwiLean.R404.Dec26DualFrame
/-! Two disjoint marked intervals on the very same west edge. At the
first exterior column their blue shoulder is exact; at the second, the
two colors can be extended to opposite outer faces without adding
contacts with the original field. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SameWest
open Set RimRead
open scoped Classical
noncomputable section
variable (f:Frame)

def large:=latticeAxisRectangle (f.a-2) (f.b+1) (f.l-1) (f.h+1)
def lo:Set Site:={z|z.1=f.a-1 ∧ f.s<z.2 ∧ z.2≤f.p ∨
    z.1=f.a-2 ∧ f.l-1≤z.2 ∧ z.2≤f.p}
def hi:Set Site:={z|z.1=f.a-1 ∧ f.t<z.2 ∧ z.2≤f.q ∨
    z.1=f.a-2 ∧ f.t<z.2 ∧ z.2≤f.h+1}
def mid:Set Site:={z|(z.1=f.a-1 ∨ z.1=f.a-2) ∧ f.p<z.2 ∧ z.2≤f.t}
def around:Set Site:={z|(z.2=f.l-1 ∨ z.2=f.h+1) ∧ f.a-1≤z.1 ∧ z.1≤f.b+1 ∨
    z.1=f.b+1 ∧ f.l≤z.2 ∧ z.2≤f.h ∨
    z.1=f.a-1 ∧ f.l≤z.2 ∧ z.2≤f.h ∧ (z.2≤f.s ∨ f.q<z.2)}
def bank (a s p:ℤ):Set Site:={z|z.1=a ∧ s≤z.2 ∧ z.2≤p}
def perimeter:Set Site:={z|z.1=f.b ∨ z.2=f.l ∨ z.2=f.h ∨ z.1=f.a ∧ (z.2≤f.s ∨ f.q≤z.2)}
def blue (U:Set Site):=((U∩f.room)∪hi f)∪lo f
def red (U:Set Site):=((Uᶜ∩f.room)∪around f)∪mid f

theorem shores (gap:f.p<f.t)(z:Site)(inc:z∈f.room):
    (z∈shore (lo f) ↔ z∈bank f.a f.s f.p) ∧
    (z∈shore (hi f) ↔ z∈bank f.a f.t f.q) ∧
    (z∈shore (mid f) ↔ z∈bank f.a f.p f.t) ∧
    (z∈shore (around f) ↔ z∈perimeter f):=by
  obtain ⟨x,y⟩:=z
  change f.a≤x ∧ x≤f.b ∧ f.l≤y ∧ y≤f.h at inc
  have sp:=f.sp;have tq:=f.tq;have wide:=f.wide;have ls:=f.ls;have qh:=f.qh
  simp only [Frame.shore_six,lo,hi,mid,around,perimeter,bank,mem_ofPred_eq]
  refine ⟨?_,?_,?_,?_⟩ <;>omega

theorem lo_hi_off (gap:f.p<f.t): Disjoint (lo f) (hi f) := by
  apply disjoint_left.mpr
  rintro ⟨x,y⟩ p q
  simp only [lo,hi,mem_ofPred_eq] at p q
  omega

theorem lo_hi_apart (gap:f.p<f.t): ∀x∈lo f,∀y∈hi f,¬adjacent x y:=by
  rintro ⟨x,y⟩ p ⟨X,Y⟩ q e
  have E:=(Frame.enum_adjacent ..).mp e
  simp only [lo,hi,mem_ofPred_eq] at p q
  omega

theorem mid_around_off : Disjoint (mid f) (around f) := by
  apply disjoint_left.mpr
  rintro ⟨x,y⟩ p q
  have sp:=f.sp;have tq:=f.tq;have wide:=f.wide;have ls:=f.ls;have qh:=f.qh
  simp only [mid,around,mem_ofPred_eq] at p q
  omega

theorem mid_around_apart: ∀x∈mid f,∀y∈around f,¬adjacent x y:=by
  rintro ⟨x,y⟩ p ⟨X,Y⟩ q e
  have E:=(Frame.enum_adjacent ..).mp e
  have sp:=f.sp;have tq:=f.tq;have wide:=f.wide;have ls:=f.ls;have qh:=f.qh
  simp only [mid,around,mem_ofPred_eq] at p q
  omega

theorem blue_sub (U:Set Site):blue f U⊆large f:=by
  intro z inc
  have sp:=f.sp;have tq:=f.tq;have wide:=f.wide;have ls:=f.ls;have qh:=f.qh
  have ph:=f.ph;have lt':=f.lt'
  simp only [blue,hi,lo,large,Frame.room,latticeAxisRectangle,mem_union,mem_inter_iff,mem_ofPred_eq] at inc ⊢
  omega

theorem red_exact (gap:f.p<f.t)(U:Set Site):large f∩(blue f U)ᶜ=red f U:=by
  ext ⟨x,y⟩
  have sp:=f.sp;have tq:=f.tq;have wide:=f.wide;have ls:=f.ls;have qh:=f.qh
  simp only [blue,red,hi,lo,mid,around,large,Frame.room,latticeAxisRectangle,mem_union,
    mem_inter_iff,mem_compl_iff,mem_ofPred_eq]
  by_cases u:(x,y)∈U <;>simp only [u,true_and,false_and,not_true_eq_false,not_false_eq_true,
    false_or] <;>omega

#print axioms shores
#print axioms mid_around_apart
#print axioms red_exact
end
end KiwiLean.R404.Triangular.Drive.BankDual.SameWest
