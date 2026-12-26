import KiwiLean.R404.Dec25CorridorSlitRectangles
import KiwiLean.R398.KSHexLattice

/-! Exact ordered honeycomb perimeter of an axial rectangle. This statement
is stronger than Hausdorff approximation: individual consecutive perimeter
triangles meet across an actually exposed primal side, including the two
acute and the two obtuse corners. Coordinates are *unscaled* lattice units. -/
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.RectRim
open Set KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
open scoped Classical

inductive Side | south | east | north | west deriving DecidableEq

def Side.next : Side → Side
 | .south=>.east | .east=>.north | .north=>.west | .west=>.south

def length (D:Rect) : Side → ℤ
 | .south | .north=>2*(D.xhi-D.xlo+1)
 | .east | .west=>2*(D.yhi-D.ylo)+1

def up (x y:ℤ):Tri:=((x,y),false)
def down (x y:ℤ):Tri:=((x-1,y-1),true)

def evenKnot (D:Rect)(s:Side)(k:ℤ):Tri:=
  match s with
  | .south=>down (D.xlo+k) D.ylo
  | .east=>down (D.xhi+1) (D.ylo+k)
  | .north=>up (D.xhi-k) D.yhi
  | .west=>up (D.xlo-1) (D.yhi-k)
def oddKnot (D:Rect)(s:Side)(k:ℤ):Tri:=
  match s with
  | .south=>up (D.xlo+k) (D.ylo-1)
  | .east=>up D.xhi (D.ylo+k)
  | .north=>down (D.xhi-k) (D.yhi+1)
  | .west=>down D.xlo (D.yhi-k)

def knot (D:Rect)(s:Side)(n:ℤ):Tri:=
  if n%2=0 then evenKnot D s (n/2) else oddKnot D s (n/2)

def crossMid (D:Rect)(s:Side)(n:ℤ):Mid:=
  let k:=n/2
  match s with
  | .south=>((D.xlo+k,D.ylo-1),if n%2=0 then 1 else 2)
  | .east=>((D.xhi,D.ylo+k),if n%2=0 then 0 else 2)
  | .north=>if n%2=0 then ((D.xhi-k,D.yhi),1) else ((D.xhi-k-1,D.yhi),2)
  | .west=>if n%2=0 then ((D.xlo-1,D.yhi-k),0) else ((D.xlo-1,D.yhi-k-1),2)

theorem turns (D:Rect)(s:Side):knot D s (length D s)=knot D s.next 0:=by
  cases s <;> simp [knot,length,Side.next,evenKnot,oddKnot,down,up] <;> omega

theorem consecutive (D:Rect)(s:Side)(n:ℤ):
    let m:=crossMid D s n
    (triAt (m,false)=knot D s n ∧ triAt (m,true)=knot D s (n+1)) ∨
    (triAt (m,true)=knot D s n ∧ triAt (m,false)=knot D s (n+1)):=by
  by_cases ev:n%2=0
  · have ne:(n+1)%2≠0:=by omega
    have nd:(n+1)/2=n/2:=by omega
    cases s <;> simp [crossMid,knot,ne,ev,nd,evenKnot,oddKnot,up,down,triAt,sideShift,
      KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex.east,
      KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex.north]
  · have ne:(n+1)%2=0:=by omega
    have nd:(n+1)/2=n/2+1:=by omega
    cases s <;> simp [crossMid,knot,ne,ev,nd,evenKnot,oddKnot,up,down,triAt,sideShift,
      KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex.east,
      KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex.north] <;> omega

theorem exposed (D:Rect)(s:Side)(n:ℤ)(w:D.xlo≤D.xhi)(h:D.ylo≤D.yhi)
    (lo:0≤n)(hi:n<length D s):
    let m:=crossMid D s n
    (face₀ m∈D.sites ∧ face₁ m∉D.sites) ∨ (face₁ m∈D.sites ∧ face₀ m∉D.sites):=by
  by_cases ev:n%2=0 <;> cases s <;>
    simp [length] at hi <;>
    simp [crossMid,ev,face₀,face₁,Rect.sites,KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex.east,
      KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex.north] <;> omega

#print axioms turns
#print axioms consecutive
#print axioms exposed
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.RectRim

