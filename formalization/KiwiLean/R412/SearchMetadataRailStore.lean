import KiwiLean.R412.SearchStaticGateTests
import KiwiLean.R412.SearchForestIndexedRead
import KiwiLean.R412.SearchForestActualDeck
import KiwiLean.R412.SearchForestSerialTape
/-! Remove every semantic rail callback: fully store both natural counters
at every source/peg and the point attached to each successive ruler mark. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 320000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open ForestMeter
variable {X E:Type} {n:ℕ}
structure FrozenAxis (X:Type) where
  radial : List (X×Half)
  sites : List X
def freezeAxis (a:AxisWire X n) (xs:List X) (k:ℕ) :=
  let radial:=wholeList (fun x=>let z:=a.rad x;(z.1,z.2+z.1.pos+z.1.neg+k+6)) xs
  let ord:=physicalRange (n+1)
  let marks:=wholeList (fun j:Fin (n+1)=>let z:=a.site j;(z.1,z.2+k+3)) ord.1
  let list:=mapRecords Prod.snd marks.1
  ((⟨radial.1,list.1⟩:FrozenAxis X),radial.2+ord.2+marks.2+list.2+6)
theorem freezeAxis_values (a:AxisWire X n) (xs:List X) (k:ℕ) :
    (freezeAxis a xs k).1.radial=xs.map (fun x=>(x,(a.rad x).1)) ∧
    (freezeAxis a xs k).1.sites=(List.finRange (n+1)).map (fun j=>(a.site j).1) := by
  simp only [freezeAxis,wholeList_val,physicalRange_val,mapRecords_val,List.map_map,Function.comp_def,and_self]
def freezeFee (n x k M:ℕ):=
  (1+x*(M+M+M+k+6+4))+8*(n+2)^2+(1+(n+1)*(M+k+3+4))+(4*(n+1)+1)+6
theorem freezeAxis_cost (a:AxisWire X n) (xs:List X) (k M:ℕ)
    (R:∀x,(a.rad x).1.cap≤M ∧ (a.rad x).2≤M) (S:∀j,(a.site j).2≤M) :
    (freezeAxis a xs k).2≤freezeFee n xs.length k M := by
  have B (x:X): (a.rad x).2+(a.rad x).1.pos+(a.rad x).1.neg+k+6≤M+M+M+k+6 := by
    have H:=R x;rcases max_le_iff.mp H.1 with ⟨p,q⟩;omega
  have C:=wholeList_work (fun x=>let z:=a.rad x;(z.1,z.2+z.1.pos+z.1.neg+k+6)) xs _ (fun x _=>B x)
  let g:=fun j:Fin (n+1)=>let z:=a.site j;(z.1,z.2+k+3)
  have D:=wholeList_work g (physicalRange (n+1)).1 (M+k+3)
    (fun j _=>Nat.add_le_add_right (Nat.add_le_add_right (S j) k) 3)
  have E:=(mapRecords_cost Prod.snd (wholeList g (physicalRange (n+1)).1).1)
  have L:(physicalRange (n+1)).1.length=n+1:=by rw [physicalRange_val,List.length_finRange]
  have P:(wholeList g (physicalRange (n+1)).1).1.length=n+1:=by rw [wholeList_val,List.length_map,L]
  rw [P] at E
  rw [L] at D
  dsimp only [freezeAxis,freezeFee]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add C (physicalRange_cost (n+1))) D) E.le) 6
def FrozenAxis.radialRead [DecidableEq X] (z:FrozenAxis X) (k:ℕ) (x:X) :=
  let q:=pegRead Half.zero x z.radial
  (q.1,q.2*(k+2)+q.1.pos+q.1.neg+4)
def FrozenAxis.siteRead (z:FrozenAxis X) (o:X) (k j:ℕ) :=
  let q:=ordinalRead z.sites j
  (q.1.getD o,q.2*(k+2)+k+4)
theorem frozenRad_actual [DecidableEq X] (a:AxisWire X n) (xs:List X) (H:∀u,u∈xs) (k u:ℕ) (x:X):
    ((freezeAxis a xs k).1.radialRead u x).1=(a.rad x).1 := by
  change (pegRead Half.zero x _).1=_
  rw [(freezeAxis_values a xs k).1]
  exact pegRead_on Half.zero _ _ _ (H x)
theorem frozenSite_actual (a:AxisWire X n) (xs:List X) (k u:ℕ) (o:X) (j:Fin (n+1)) :
    ((freezeAxis a xs k).1.siteRead o u j.val).1=(a.site j).1 := by
  change (ordinalRead _ j.val).1.getD o=_
  rw [(freezeAxis_values a xs k).2,ordinalRead_val,List.getElem?_map,List.getElem?_eq_getElem (by simpa only [List.length_finRange] using j.isLt)]
  simp
theorem frozenRad_cost [DecidableEq X] (a:AxisWire X n) (xs:List X) (H:∀u,u∈xs)
    (k u M:ℕ) (R:∀x,(a.rad x).1.cap≤M) (x:X):
    ((freezeAxis a xs k).1.radialRead u x).2≤(3*xs.length+1)*(u+2)+M+M+4 := by
  let z:=(freezeAxis a xs k).1;let q:=pegRead Half.zero x z.radial
  have V:q.1=(a.rad x).1:=frozenRad_actual a xs H k u x
  have B:=max_le_iff.mp (R x)
  have C:=pegRead_work Half.zero x z.radial
  have L:z.radial.length=xs.length:=by rw [(freezeAxis_values a xs k).1,List.length_map]
  rw [L] at C
  change q.2*(u+2)+q.1.pos+q.1.neg+4≤_;rw [V]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ C) B.1) B.2) 4
theorem frozenSite_cost (z:FrozenAxis X) (o:X) (k j:ℕ) :
    (z.siteRead o k j).2≤(3*j+2)*(k+2)+k+4 :=
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ (ordinalRead_cost z.sites j)) k) 4
#print axioms frozenRad_actual
#print axioms frozenSite_actual
#print axioms freezeAxis_cost
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
