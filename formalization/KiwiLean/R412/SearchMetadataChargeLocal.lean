import KiwiLean.R412.SearchMetadataPublishDense
import KiwiLean.R412.SearchStaticGrowthCircuit
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option linter.unusedSimpArgs false
namespace KiwiLean.R412.BitWork
open Routing Frame.Stored Diagram.Search Diagram.Search.StaticMeter Diagram.Search.ForestMeter
namespace ChargeCircuit
variable {A:Type} {s:A→ℕ}
def ceiling (a b:Growing s):Growing s:=⟨fun x=>max (a.read x) (b.read x),(a.bound.add b.bound).mono (fun _=>max_le (Nat.le_add_right ..) (Nat.le_add_left ..))⟩
theorem ceiling_read (a b:Growing s) (x:A):(ceiling a b).read x=max (a.read x) (b.read x):=rfl
theorem add_read (a b:Growing s) (x:A):(a+b).read x=a.read x+b.read x:=rfl
theorem mul_read (a b:Growing s) (x:A):(a*b).read x=a.read x*b.read x:=rfl
theorem pow_read (a:Growing s) (n:ℕ) (x:A):(a^n).read x=a.read x^n:=rfl
theorem nat_read (n:ℕ) (x:A):(@OfNat.ofNat (Growing s) n _).read x=n:=rfl
def c_arcBill (f P K L:Growing s):Growing s:=
  1+f*(K+P*(L+3)+3*P+2)+5*(f*P)+3
theorem read_arcBill (f P K L:Growing s) (x:A):(c_arcBill f P K L).read x=arcBill (f.read x) (P.read x) (K.read x) (L.read x):=by
  simp only [c_arcBill,arcBill,add_read,mul_read,pow_read,nat_read,ceiling_read];rfl
def c_finishLookupBill (e f y v k:Growing s):Growing s:=
  (3*(e+f+y+v)+2)*(k+1)+k+3
theorem read_finishLookupBill (e f y v k:Growing s) (x:A):(c_finishLookupBill e f y v k).read x=finishLookupBill (e.read x) (f.read x) (y.read x) (v.read x) (k.read x):=by
  simp only [c_finishLookupBill,finishLookupBill,add_read,mul_read,pow_read,nat_read,ceiling_read];rfl
def c_tapeReadCost (n:Growing s):Growing s:=
  3*n^2+2+220*(n+2)^2
theorem read_tapeReadCost (n:Growing s) (x:A):(c_tapeReadCost n).read x=tapeReadCost (n.read x):=by
  simp only [c_tapeReadCost,tapeReadCost,add_read,mul_read,pow_read,nat_read,ceiling_read];rfl
def c_graphBakeBill (m c width:Growing s):Growing s:=
  (4*(m+2)^6*(c+1)+m^2+3)*(width+2)+5
theorem read_graphBakeBill (m c width:Growing s) (x:A):(c_graphBakeBill m c width).read x=graphBakeBill (m.read x) (c.read x) (width.read x):=by
  simp only [c_graphBakeBill,graphBakeBill,add_read,mul_read,pow_read,nat_read,ceiling_read];rfl
def c_pieceTime (len f E:Growing s):Growing s:=
  1+len*(E+f+2)
theorem read_pieceTime (len f E:Growing s) (x:A):(c_pieceTime len f E).read x=pieceTime (len.read x) (f.read x) (E.read x):=by
  simp only [c_pieceTime,pieceTime,add_read,mul_read,pow_read,nat_read,ceiling_read];rfl
def c_pathTime (n z q f P K E:Growing s):Growing s:=
  c_pieceTime q f E+K+E+E+(P+1)*(n+z+1)+7
theorem read_pathTime (n z q f P K E:Growing s) (x:A):(c_pathTime n z q f P K E).read x=pathTime (n.read x) (z.read x) (q.read x) (f.read x) (P.read x) (K.read x) (E.read x):=by
  simp only [c_pathTime,pathTime,add_read,mul_read,pow_read,nat_read,ceiling_read,read_pieceTime];rfl
def c_visitBound (n K:Growing s):Growing s:=
  1+n*(K+4)+8*(n+1)^2+3
theorem read_visitBound (n K:Growing s) (x:A):(c_visitBound n K).read x=visitBound (n.read x) (K.read x):=by
  simp only [c_visitBound,visitBound,add_read,mul_read,pow_read,nat_read,ceiling_read];rfl
def c_hostVisitBound (n z e f y v k:Growing s):Growing s:=
  let E:=c_finishLookupBill e f y v k
  let M:=E+(2*n+z+n+6)+3
  (2*y+f*(n+z)+(n+z))*c_visitBound y M+c_visitBound f (2*E+M+M+5)+4*v*c_visitBound v M+8
theorem read_hostVisitBound (n z e f y v k:Growing s) (x:A):(c_hostVisitBound n z e f y v k).read x=hostVisitBound (n.read x) (z.read x) (e.read x) (f.read x) (y.read x) (v.read x) (k.read x):=by
  simp only [c_hostVisitBound,hostVisitBound,add_read,mul_read,pow_read,nat_read,ceiling_read,read_finishLookupBill,read_visitBound];rfl
def c_perPathBound (n z e f y v k r P K:Growing s):Growing s:=
  let E:=c_finishLookupBill e f y v k;let t:=n+z
  (5+t*y+2*f*t+t)*(c_pathTime n z r f P K E+(1+(P+2)*((2*n+z+n+6)+4))+(3*(P+2)+1)+3)+
    (2*((P+2)+1)+t*t)*(c_pieceTime r f E+2*(5*n+z+9)+3)+9
theorem read_perPathBound (n z e f y v k r P K:Growing s) (x:A):(c_perPathBound n z e f y v k r P K).read x=perPathBound (n.read x) (z.read x) (e.read x) (f.read x) (y.read x) (v.read x) (k.read x) (r.read x) (P.read x) (K.read x):=by
  simp only [c_perPathBound,perPathBound,add_read,mul_read,pow_read,nat_read,ceiling_read,read_finishLookupBill,read_pieceTime,read_pathTime];rfl
def c_ordinalPathBill (n z t f P K q:Growing s):Growing s:=
  1+q*(f+2)+K+(P+1)*(n+z+1)+4+(P+3)*(n+z+t+1)
theorem read_ordinalPathBill (n z t f P K q:Growing s) (x:A):(c_ordinalPathBill n z t f P K q).read x=ordinalPathBill (n.read x) (z.read x) (t.read x) (f.read x) (P.read x) (K.read x) (q.read x):=by
  simp only [c_ordinalPathBill,ordinalPathBill,add_read,mul_read,pow_read,nat_read,ceiling_read];rfl
def c_ordinalFeeBill (n z t f K q:Growing s):Growing s:=
  1+q*(f+2)+K+3+2*(n+z+t+1)
theorem read_ordinalFeeBill (n z t f K q:Growing s) (x:A):(c_ordinalFeeBill n z t f K q).read x=ordinalFeeBill (n.read x) (z.read x) (t.read x) (f.read x) (K.read x) (q.read x):=by
  simp only [c_ordinalFeeBill,ordinalFeeBill,add_read,mul_read,pow_read,nat_read,ceiling_read];rfl
#print axioms read_ordinalFeeBill
end ChargeCircuit
end KiwiLean.R412.BitWork
