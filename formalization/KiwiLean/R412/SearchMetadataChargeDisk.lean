import KiwiLean.R412.SearchMetadataChargeChecks
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option linter.unusedSimpArgs false
namespace KiwiLean.R412.BitWork
open Routing Frame.Stored Diagram.Search Diagram.Search.StaticMeter Diagram.Search.ForestMeter
namespace ChargeCircuit
variable {A:Type} {s:A→ℕ}
def c_nameBill (n z:Growing s):Growing s:=
  32*(n+z+2)^2+2
theorem read_nameBill (n z:Growing s) (x:A):(c_nameBill n z).read x=nameBill (n.read x) (z.read x):=by
  simp only [c_nameBill,nameBill,add_read,mul_read,pow_read,nat_read,ceiling_read];rfl
def c_arrayBill (k c:Growing s):Growing s:=
  1+k*(c+3)+(k+1)*(k+2)+3
theorem read_arrayBill (k c:Growing s) (x:A):(c_arrayBill k c).read x=arrayBill (k.read x) (c.read x):=by
  simp only [c_arrayBill,arrayBill,add_read,mul_read,pow_read,nat_read,ceiling_read];rfl
def c_edgeBill (n z B K:Growing s):Growing s:=
  let c:=K+32*(B+2)^2+2
  c_arrayBill n (c_arrayBill n c)+c_arrayBill n (c_arrayBill z c)+c_arrayBill z (c_arrayBill n c)+c_arrayBill z (c_arrayBill z c)+5
theorem read_edgeBill (n z B K:Growing s) (x:A):(c_edgeBill n z B K).read x=edgeBill (n.read x) (z.read x) (B.read x) (K.read x):=by
  simp only [c_edgeBill,edgeBill,add_read,mul_read,pow_read,nat_read,ceiling_read,read_arrayBill];rfl
def c_diskBill (n z f y v P K B L E:Growing s):Growing s:=
  1+5*(32*(n+z+f+y+v+2)^2+3)+c_arrayBill f (K+(1+P*(c_nameBill n z+3))+3)+c_arrayBill f (c_edgeBill n z B L)+
    c_arrayBill f (E+32*(y+2)^2+2)+c_arrayBill f (E+32*(y+2)^2+2)+c_arrayBill y (E+c_nameBill n z+3)+
    c_arrayBill v (E+c_nameBill n z+3)+8
theorem read_diskBill (n z f y v P K B L E:Growing s) (x:A):(c_diskBill n z f y v P K B L E).read x=diskBill (n.read x) (z.read x) (f.read x) (y.read x) (v.read x) (P.read x) (K.read x) (B.read x) (L.read x) (E.read x):=by
  simp only [c_diskBill,diskBill,add_read,mul_read,pow_read,nat_read,ceiling_read,read_nameBill,read_arrayBill,read_edgeBill];rfl
def c_bakeBill (n z f y v q P K N B L E:Growing s):Growing s:=
  c_diskBill n z f y v (P+2) (1+q*(f+2)+K+(P+1)*(n+z+1)+4) (ceiling N B) (1+q*(f+2)+L+3) E
theorem read_bakeBill (n z f y v q P K N B L E:Growing s) (x:A):(c_bakeBill n z f y v q P K N B L E).read x=bakeBill (n.read x) (z.read x) (f.read x) (y.read x) (v.read x) (q.read x) (P.read x) (K.read x) (N.read x) (B.read x) (L.read x) (E.read x):=by
  simp only [c_bakeBill,bakeBill,add_read,mul_read,pow_read,nat_read,ceiling_read,read_diskBill];rfl
def c_publishDenseBill (n z e f y v k r P K N B C guard:Growing s):Growing s:=
  let E:=c_finishLookupBill e f y v k+1
  let F:=c_examineBill (n+z) f y v n (ceiling N B) (P+2) (c_ordinalPathBill n z (n+z) f P K r)
      (c_ordinalFeeBill n z (n+z) f C r) (2*(f*(P+2)))+3
  (guard+F+4+c_bakeBill n z f y v r P K N B C E+4)+
    c_visitBound f (c_perPathBound n z e f y v k r P K)+c_hostVisitBound n z e f y v k+
    (8*(v+1)^2+c_graphBakeBill v (c_tapeReadCost v) k+4)+8
theorem read_publishDenseBill (n z e f y v k r P K N B C guard:Growing s) (x:A):(c_publishDenseBill n z e f y v k r P K N B C guard).read x=publishDenseBill (n.read x) (z.read x) (e.read x) (f.read x) (y.read x) (v.read x) (k.read x) (r.read x) (P.read x) (K.read x) (N.read x) (B.read x) (C.read x) (guard.read x):=by
  simp only [c_publishDenseBill,publishDenseBill,add_read,mul_read,pow_read,nat_read,ceiling_read,read_finishLookupBill,read_tapeReadCost,read_graphBakeBill,read_visitBound,read_hostVisitBound,read_perPathBound,read_ordinalPathBill,read_ordinalFeeBill,read_examineBill,read_bakeBill];rfl
#print axioms read_publishDenseBill
end ChargeCircuit
end KiwiLean.R412.BitWork
