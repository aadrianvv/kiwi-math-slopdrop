import KiwiLean.R404.Dec26PhysicalBankDual
import KiwiLean.R404.Dec25CorridorSlitRectangles

/-! A same-field zero-error reduction of arbitrary mixed Boolean panels of
opposite vertical wall queries to genuine OPEN segment-to-segment queries.
Each negative-blue vote is a disjunction of at most nine positive-open links
in its original board. Zero-length corner tails are dropped/duplicated
into the full horizontal edge; every remaining port has positive length. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual
open Set RimRead GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

inductive Piece | span | left | right deriving DecidableEq
instance : Fintype Piece := ⟨{.span,.left,.right},fun j => by cases j <;> simp⟩

theorem exists_piece (P:Piece→Prop): (∃i,P i) ↔ P .span ∨ P .left ∨ P .right:=by
  constructor
  · rintro ⟨i,hi⟩
    cases i <;> tauto
  rintro (a|a|a)
  · exact ⟨.span,a⟩
  · exact ⟨.left,a⟩
  exact ⟨.right,a⟩

namespace Frame
variable (f:Frame)

def roomRect:Rect:=⟨f.a,f.b,f.l,f.h⟩
def westRect:Rect:=⟨f.a,f.a,f.s,f.p⟩
def eastRect:Rect:=⟨f.b,f.b,f.t,f.q⟩
def row (y:ℤ):Rect:=⟨f.a,f.b,y,y⟩
def col (x lo hi:ℤ):Rect:=⟨x,x,lo,hi⟩
def loPort : Piece→Rect
  | .span => f.row f.l
  | .left => if f.l<f.s then col f.a f.l f.s else f.row f.l
  | .right => if f.l<f.t then col f.b f.l f.t else f.row f.l
def hiPort : Piece→Rect
  | .span => f.row f.h
  | .left => if f.p<f.h then col f.a f.p f.h else f.row f.h
  | .right => if f.q<f.h then col f.b f.q f.h else f.row f.h

def posSeg (P:Rect) := (P.xlo=P.xhi ∧ P.ylo<P.yhi) ∨ (P.ylo=P.yhi ∧ P.xlo<P.xhi)

private theorem row_valid (y:ℤ)(lo:f.l≤y)(hi:y≤f.h):
    (f.row y).inside f.roomRect ∧ posSeg (f.row y):=
  ⟨⟨le_rfl,le_rfl,lo,hi⟩,Or.inr ⟨rfl,f.wide⟩⟩
private theorem col_valid (x a b:ℤ)(xl:f.a≤x)(xh:x≤f.b)(lo:f.l≤a)(hi:b≤f.h)(gap:a<b):
    (col x a b).inside f.roomRect ∧ posSeg (col x a b):=
  ⟨⟨xl,xh,lo,hi⟩,Or.inl ⟨rfl,gap⟩⟩

theorem low_valid (i:Piece): (f.loPort i).inside f.roomRect ∧ posSeg (f.loPort i):=by
  cases i with
  | span => exact f.row_valid _ le_rfl f.tall.le
  | left =>
    by_cases h:f.l<f.s
    · simpa only [loPort,ite_eq_left h] using f.col_valid _ _ _ le_rfl f.wide.le le_rfl (f.sp.le.trans f.ph) h
    simpa only [loPort,ite_eq_right h] using f.row_valid _ le_rfl f.tall.le
  | right =>
    by_cases h:f.l<f.t
    · simpa only [loPort,ite_eq_left h] using f.col_valid _ _ _ f.wide.le le_rfl le_rfl (f.tq.le.trans f.qh) h
    simpa only [loPort,ite_eq_right h] using f.row_valid _ le_rfl f.tall.le
theorem high_valid (i:Piece): (f.hiPort i).inside f.roomRect ∧ posSeg (f.hiPort i):=by
  cases i with
  | span => exact f.row_valid _ f.tall.le le_rfl
  | left =>
    by_cases h:f.p<f.h
    · simpa only [hiPort,ite_eq_left h] using f.col_valid _ _ _ le_rfl f.wide.le (f.ls.trans f.sp.le) le_rfl h
    simpa only [hiPort,ite_eq_right h] using f.row_valid _ f.tall.le le_rfl
  | right =>
    by_cases h:f.q<f.h
    · simpa only [hiPort,ite_eq_left h] using f.col_valid _ _ _ f.wide.le le_rfl (f.lt'.trans f.tq.le) le_rfl h
    simpa only [hiPort,ite_eq_right h] using f.row_valid _ f.tall.le le_rfl

theorem bottom_iff (z:Site)(inc:z∈f.room): z∈f.bottom ↔ ∃i,z∈(f.loPort i).sites:=by
  rw [exists_piece]
  obtain ⟨a,b,l,h,s,p,t,q,wide,tall,ls,sp,ph,lt',tq,qh⟩:=f
  simp only [loPort,bottom,room,latticeAxisRectangle,mem_ofPred_eq] at inc ⊢
  split_ifs <;> simp only [row,col,Rect.sites,mem_ofPred_eq] <;> omega
theorem top_iff (z:Site)(inc:z∈f.room): z∈f.top ↔ ∃i,z∈(f.hiPort i).sites:=by
  rw [exists_piece]
  obtain ⟨a,b,l,h,s,p,t,q,wide,tall,ls,sp,ph,lt',tq,qh⟩:=f
  simp only [hiPort,top,room,latticeAxisRectangle,mem_ofPred_eq] at inc ⊢
  split_ifs <;> simp only [row,col,Rect.sites,mem_ofPred_eq] <;> omega

theorem ports_off (i j:Piece): Disjoint (f.loPort i).sites (f.hiPort j).sites:=by
  apply disjoint_left.mpr
  intro z low high
  have inside:z∈f.room := Rect.inside_sub (f.low_valid i).1 low
  have ib:=(f.bottom_iff z inside).mpr ⟨i,low⟩
  have it:=(f.top_iff z inside).mpr ⟨j,high⟩
  obtain ⟨a,b,l,h,s,p,t,q,wide,tall,ls,sp,ph,lt',tq,qh⟩:=f
  simp only [bottom,top,mem_ofPred_eq] at ib it
  omega

theorem blue_absence_as_open (O:Set Site) :
    (¬across (Oᶜ∩f.room) f.westRect.sites f.eastRect.sites) ↔
      ∃i j,across (O∩f.room) (f.loPort i).sites (f.hiPort j).sites:=by
  have ew:∀z∈f.room,z∈f.westRect.sites ↔ z∈f.west:=by
    intro z _
    simp only [westRect,west,Rect.sites,mem_ofPred_eq]
    omega
  have ee:∀z∈f.room,z∈f.eastRect.sites ↔ z∈f.east:=by
    intro z _
    simp only [eastRect,east,Rect.sites,mem_ofPred_eq]
    omega
  rw [across_replace_inside (U:=Oᶜ∩f.room) inter_subset_right ew ee,f.lower_upper_complement,compl_compl]
  constructor
  · rintro ⟨x,hx,y,hy,w⟩
    obtain ⟨i,ip⟩:=(f.bottom_iff x w.1.2).mp hx
    obtain ⟨j,jp⟩:=(f.top_iff y w.target_mem.2).mp hy
    exact ⟨i,j,x,ip,y,jp,w⟩
  rintro ⟨i,j,x,ip,y,jp,w⟩
  exact ⟨x,(f.bottom_iff _ w.1.2).mpr ⟨i,ip⟩,y,(f.top_iff _ w.target_mem.2).mpr ⟨j,jp⟩,w⟩

def signedRead (b:Bool)(O:Set Site):Prop:=
  if b then across (O∩f.room) f.westRect.sites f.eastRect.sites
  else ¬across (Oᶜ∩f.room) f.westRect.sites f.eastRect.sites
def openRead (b:Bool)(O:Set Site):Prop:=
  if b then across (O∩f.room) f.westRect.sites f.eastRect.sites
  else ∃i j,across (O∩f.room) (f.loPort i).sites (f.hiPort j).sites

theorem mixed_boolean_exact {ι:Type*}(D:ι→Frame)(c:ι→Bool)
    (prog:(ι→Prop)→Prop)(O:Set Site):
    prog (fun i=>(D i).signedRead (c i) O) ↔ prog (fun i=>(D i).openRead (c i) O):=by
  have eq:(fun i=>(D i).signedRead (c i) O)=(fun i=>(D i).openRead (c i) O):=by
    funext i
    apply propext
    cases h:c i
    · simpa only [signedRead,openRead,Bool.false_eq_true,ite_false] using (D i).blue_absence_as_open O
    rfl
  rw [eq]

#print axioms blue_absence_as_open
#print axioms mixed_boolean_exact
end Frame
end
end KiwiLean.R404.Triangular.Drive.BankDual
