import KiwiLean.R412.SearchMetadataPricePath
import KiwiLean.R412.SearchMetadataOrdinalForms
import KiwiLean.R412.SearchMetadataWireCount
import KiwiLean.R412.SearchMetadataSumCodes
import KiwiLean.R412.SearchTerminalExamineCost
/-! An exhaustive, phase-by-phase primitive read tariff for physical
terminal verification and publication. Branches may short-circuit: the
full scan is charged even then. No size of a computed order is guessed;
the actual rendered path is traversed to read its length. -/
set_option autoImplicit false
set_option maxHeartbeats 320000
namespace KiwiLean.R412.BitWork
open Routing Diagram.Search Diagram.Search.StaticMeter Diagram.Search.ForestMeter Stretch.Cone.Run
variable {n z e f y v:ℕ}
def visitSum {A:Type} (pay:A→ℕ):List A→ℕ
  | []=>1
  | x::xs=>pay x+visitSum pay xs+4
def visitRange (n:ℕ) (pay:Fin n→ℕ):ℕ:=
  let r:=physicalRange n;visitSum pay r.1+r.2+3
def visitBound (n K:ℕ):=1+n*(K+4)+8*(n+1)^2+3
theorem visitSum_cost {A:Type} (pay:A→ℕ) (l:List A) (K:ℕ) (h:∀x∈l,pay x≤K):
    visitSum pay l≤1+l.length*(K+4) := by
  induction l with
  | nil=>simp [visitSum]
  | cons x r ih=>
    have H:=h x (by simp);have I:=ih (fun u hu=>h _ (List.mem_cons_of_mem _ hu))
    rw [visitSum,List.length_cons,Nat.succ_mul];omega
theorem visitRange_cost (n:ℕ) (pay:Fin n→ℕ) (K:ℕ) (h:∀i,pay i≤K):
    visitRange n pay≤visitBound n K := by
  have B:=visitSum_cost pay (physicalRange n).1 K (fun i _=>h i)
  rw [physicalRange_val,List.length_finRange] at B
  exact Nat.add_le_add_right (Nat.add_le_add (show visitSum pay (physicalRange n).1≤1+n*(K+4) by rw [physicalRange_val];exact B) (physicalRange_cost n)) 3
/-- Fixed topology reads: two placement lookups per injectivity pair;
two gap/vertex endpoints per ribbon; one vertex per freshness triple;
one vertex per coverage test. Disjointness uses only metered paths. -/
def hostVisits (a:FinishArrays n e f y z v) (k:ℕ):ℕ :=
  let mark:=fun i:Fin y=>let u:=a.vertex.atId k i;u.2+(fuseName n z u.1).2+3
  let ends:=fun j:Fin f=>let g:=a.gap.atId k j;2*g.2+mark g.1.a+mark g.1.b+5
  let embed:=fun i:Fin v=>let u:=a.input.atId k i;u.2+(fuseName n z u.1).2+3
  (2*y+f*(n+z)+(n+z))*visitRange y mark+visitRange f ends+4*v*visitRange v embed+8
def hostVisitBound (n z e f y v k:ℕ):ℕ :=
  let E:=finishLookupBill e f y v k
  let M:=E+(2*n+z+n+6)+3
  (2*y+f*(n+z)+(n+z))*visitBound y M+visitBound f (2*E+M+M+5)+4*v*visitBound v M+8
theorem hostVisits_cost (a:FinishArrays n e f y z v) (k:ℕ):
    hostVisits a k≤hostVisitBound n z e f y v k := by
  let E:=finishLookupBill e f y v k
  let M:=E+(2*n+z+n+6)+3
  let mark:=fun i:Fin y=>let u:=a.vertex.atId k i;u.2+(fuseName n z u.1).2+3
  let ends:=fun j:Fin f=>let g:=a.gap.atId k j;2*g.2+mark g.1.a+mark g.1.b+5
  let emb:=fun i:Fin v=>let u:=a.input.atId k i;u.2+(fuseName n z u.1).2+3
  have m (i):mark i≤M:=Nat.add_le_add_right (Nat.add_le_add ((a.lookup_fee k).2.2.1 i) (fuseName_read n z _).2) 3
  have h (j):ends j≤2*E+M+M+5:=Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ ((a.lookup_fee k).2.1 j)) (m _)) (m _)) 5
  have t (i):emb i≤M:=Nat.add_le_add_right (Nat.add_le_add ((a.lookup_fee k).2.2.2 i) (fuseName_read n z _).2) 3
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (visitRange_cost y mark M m))
    (visitRange_cost f ends _ h)) (Nat.mul_le_mul_left _ (visitRange_cost v emb M t))) 8
/-- Each gap's path appears twice in ribbon, once per freshness
triple, twice per disjointness triple, once per covered output vertex,
and once in each of the fee/arc/archive passes. The archive writes
all (n+z)^2 fees, not merely consecutive ones. -/
def pathVisits (a:FinishArrays n e f y z v) (k:ℕ) (xs:List (Fin e)) (order:Fin e→List (Fin n)×ℕ) (g:Fin f):ℕ:=
  let p:=payPath a k xs order g
  let names:=visitSum (fun u=>(fuseName n z u).2) p.1
  let m:=wireLength p.1
  let q:=payPiece a k g xs
  let t:=n+z
  (5+t*y+2*f*t+t)*(p.2+names+m.2+3)+(2*(m.1+1)+t*t)*(q.2+2*(5*n+z+9)+3)+9
def perPathBound (n z e f y v k r P K:ℕ):ℕ:=
  let E:=finishLookupBill e f y v k;let t:=n+z
  (5+t*y+2*f*t+t)*(pathTime n z r f P K E+(1+(P+2)*((2*n+z+n+6)+4))+(3*(P+2)+1)+3)+
    (2*((P+2)+1)+t*t)*(pieceTime r f E+2*(5*n+z+9)+3)+9
theorem pathVisits_cost (a:FinishArrays n e f y z v) (k:ℕ) (xs:List (Fin e)) (order:Fin e→List (Fin n)×ℕ)
    (P K:ℕ) (hp:∀i,(order i).1.length≤P) (hk:∀i,(order i).2≤K) (g:Fin f):
    pathVisits a k xs order g≤perPathBound n z e f y v k xs.length P K := by
  let p:=payPath a k xs order g
  obtain ⟨hl,ht⟩:=payPath_cost a k xs order g P K hp hk
  let E:=finishLookupBill e f y v k
  have m:visitSum (fun u=>(fuseName n z u).2) p.1≤1+(P+2)*((2*n+z+n+6)+4):=
    (visitSum_cost _ _ _ (fun u _=>(fuseName_read n z u).2)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _)
  have L:=wireLength_eq p.1
  have N:(wireLength p.1).1≤P+2:=L.1.trans_le hl
  have M:(wireLength p.1).2≤3*(P+2)+1:=L.2.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left _ hl) 1)
  have A:=payPiece_cost a k g xs
  unfold pathVisits perPathBound;dsimp only
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add ht m) M) 3))
    (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add_right N 1)) _)
      (Nat.add_le_add_right (Nat.add_le_add_right A _) 3))) 9
#print axioms hostVisits_cost
#print axioms pathVisits_cost
end KiwiLean.R412.BitWork
