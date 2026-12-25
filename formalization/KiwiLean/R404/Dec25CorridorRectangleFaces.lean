import KiwiLean.R404.Dec25CorridorLiteralSideStrip
import KiwiLean.R404.Dec25CorridorSlitRectangles

/-! All four outward sides of a genuine integer rectangle, using only
the two actual axial symmetries (coordinate interchange and central
inversion) of the triangular lattice. The identities also cover line
segments and point rectangles. -/
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set

def Rect.axes (B:Rect)(s t:Bool):Rect:=
  let w:=if s then (⟨B.ylo,B.yhi,B.xlo,B.xhi⟩:Rect) else B
  if t then ⟨-w.xhi,-w.xlo,-w.yhi,-w.ylo⟩ else w

def Rect.grow (B:Rect)(r:ℕ):Rect:=⟨B.xlo-r,B.xhi+r,B.ylo-r,B.yhi+r⟩

def Rect.sideRead (B:Rect)(s t:Bool):Set Site:=
  let w:=B.axes s t
  orientSite s t ⁻¹' flatSide w.xlo w.xhi w.yhi

def Rect.sideApron (B:Rect)(s t:Bool)(r:ℕ):Set Site:=
  let w:=B.axes s t
  orientSite s t ⁻¹' aboveStrip w.xlo w.xhi w.yhi r

theorem Rect.axes_sites (B:Rect)(s t:Bool):
    (B.axes s t).sites=orientSite s t ⁻¹' B.sites:=by
  ext x
  cases s <;> cases t <;> simp only [Rect.axes,Rect.sites,Set.mem_preimage,Set.mem_ofPred_eq,
    orientSite,Bool.false_eq_true,ite_true,ite_false,Prod.fst_neg,Prod.snd_neg] <;> omega

theorem Rect.axes_inside {B D:Rect}(h:B.inside D)(s t:Bool):(B.axes s t).inside (D.axes s t):=by
  rcases h with ⟨wx,ex,sy,ny⟩
  cases s <;> cases t <;> simp only [Rect.axes,Rect.inside,Bool.false_eq_true,ite_true,ite_false] <;> omega

theorem Rect.axes_nonempty {B:Rect}(x:B.xlo≤B.xhi)(y:B.ylo≤B.yhi)(s t:Bool):
    (B.axes s t).xlo≤(B.axes s t).xhi ∧ (B.axes s t).ylo≤(B.axes s t).yhi:=by
  cases s <;> cases t <;> simp only [Rect.axes,Bool.false_eq_true,ite_true,ite_false] <;> omega

theorem Rect.side_subset {B:Rect}(y:B.ylo≤B.yhi)(x:B.xlo≤B.xhi)(s t:Bool):
    B.sideRead s t⊆B.sites:=by
  intro z hz
  cases s <;> cases t <;> simp only [Rect.sideRead,Rect.axes,Rect.sites,Set.mem_preimage,flatSide,
    Set.mem_ofPred_eq,orientSite,Bool.false_eq_true,ite_true,ite_false,Prod.fst_neg,Prod.snd_neg] at * <;> omega

theorem Rect.self_grow (B:Rect)(r:ℕ):B.sites ⊆ (B.grow r).sites:=by
  rintro z ⟨a,b,c,d⟩
  change _ ∧ _ ∧ _ ∧ _;dsimp [Rect.grow];omega

theorem Rect.grow_covered (B:Rect)(r:ℕ){z:Site}(h:z∈(B.grow r).sites):
    z∈B.sites ∨ ∃s t:Bool,z∈B.sideApron s t r:=by
  obtain ⟨a,b,c,d⟩:=h
  dsimp only [Rect.grow] at a b c d
  by_cases e:B.xhi<z.1
  · right;refine ⟨true,false,?_⟩;change _ ∧ _ ∧ _ ∧ _;dsimp [Rect.axes,orientSite];omega
  by_cases f:z.1<B.xlo
  · right;refine ⟨true,true,?_⟩;change _ ∧ _ ∧ _ ∧ _;dsimp [Rect.axes,orientSite];omega
  by_cases g:B.yhi<z.2
  · right;refine ⟨false,false,?_⟩;change _ ∧ _ ∧ _ ∧ _;dsimp [Rect.axes,orientSite];omega
  by_cases j:z.2<B.ylo
  · right;refine ⟨false,true,?_⟩;change _ ∧ _ ∧ _ ∧ _;dsimp [Rect.axes,orientSite];omega
  exact Or.inl ⟨by omega,by omega,by omega,by omega⟩

theorem Rect.across_or_apron (B:Rect)(r:ℕ){D P:Set Site}
    (hit:across D P (B.grow r).sites):
    across D P B.sites ∨ ∃s t:Bool,across D P (B.sideApron s t r):=by
  obtain ⟨a,ma,b,mb,w⟩:=hit
  rcases B.grow_covered r mb with old|⟨s,t,mem⟩
  · exact .inl ⟨_,ma,_,old,w⟩
  exact .inr ⟨s,t,_,ma,_,mem,w⟩

#print axioms Rect.axes_sites
#print axioms Rect.grow_covered
#print axioms Rect.across_or_apron
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam

