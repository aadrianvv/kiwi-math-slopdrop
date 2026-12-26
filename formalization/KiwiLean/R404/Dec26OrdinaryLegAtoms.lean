import KiwiLean.R404.Dec26SquareBankRectangles
import KiwiLean.R404.Dec26HardSoftRooms
/-! Honest observation inventory for a real boundary chart. On the board,
the true exposed shoulder is at most four literal rectangular line segments.
There are no interior corner error terms in this reduction. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

abbrev Side:=Bool×Bool
def boardSide (D:Rect)(s:Side):Rect:=
  if s.1 then let y:=if s.2 then D.yhi else D.ylo; ⟨D.xlo,D.xhi,y,y⟩
  else let x:=if s.2 then D.xhi else D.xlo; ⟨x,x,D.ylo,D.yhi⟩
def openSide (V D:Rect)(s:Side):Prop:=
  if s.1 then (if s.2 then D.yhi<V.yhi else V.ylo<D.ylo)
  else (if s.2 then D.xhi<V.xhi else V.xlo<D.xlo)
theorem shoulder_four (V D:Rect){z:Site}(mem:z∈D.sites):
    z∈exposed V D ↔ ∃s:Side,openSide V D s ∧ z∈(boardSide D s).sites:=by
  constructor
  · intro h
    rcases h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · exact ⟨(false,false),a,b.ge,b.le,mem.2.2⟩
    · exact ⟨(false,true),a,b.ge,b.le,mem.2.2⟩
    · exact ⟨(true,false),a,mem.1,mem.2.1,b.ge,b.le⟩
    exact ⟨(true,true),a,mem.1,mem.2.1,b.ge,b.le⟩
  rintro ⟨⟨dir,sgn⟩,active,f⟩
  cases dir <;> cases sgn
  · exact Or.inl ⟨active,le_antisymm f.2.1 f.1⟩
  · exact Or.inr (Or.inl ⟨active,le_antisymm f.2.1 f.1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨active,le_antisymm f.2.2.2 f.2.2.1⟩))
  exact Or.inr (Or.inr (Or.inr ⟨active,le_antisymm f.2.2.2 f.2.2.1⟩))

-- Arbitrary terminal families are permitted, which makes the identical
-- argument cover positive open ports and the fixed exposed shoulder.
theorem read_union_bank {ι κ:Type*}{W D A B:Set Site}(sub:W⊆D)
    (L:ι→Set Site)(M:κ→Set Site)(flags:ι→Prop)(tests:κ→Prop)
    (left:∀a∈D,a∈A ↔ ∃i,flags i ∧ a∈L i)
    (right:∀a∈D,a∈B ↔ ∃i,tests i ∧ a∈M i):
    across W A B ↔ ∃i j,flags i ∧ tests j ∧ across W (L i) (M j):=by
  constructor
  · rintro ⟨a,ma,b,mb,path⟩
    obtain ⟨i,flag,includeA⟩:=(left a (sub path.1)).mp ma
    obtain ⟨j,test,includeB⟩:=(right b (sub path.target_mem)).mp mb
    exact ⟨i,j,flag,test,a,includeA,b,includeB,path⟩
  rintro ⟨i,j,flag,test,a,inA,b,inB,path⟩
  exact ⟨a,(left a (sub path.1)).mpr ⟨i,flag,inA⟩,b,
    (right b (sub path.target_mem)).mpr ⟨j,test,inB⟩,path⟩

#print axioms shoulder_four
#print axioms read_union_bank
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
