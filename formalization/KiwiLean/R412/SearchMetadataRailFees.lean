import KiwiLean.R412.SearchMetadataRailHeads
import KiwiLean.R412.SearchMetadataAxisCost

section
/-! ## SearchMetadataRailFees -/
/-! Close all emitted scalar rail query bills on a literal arbitrary
candidate. The only conditions concern the original stream and its tag
table size, and are independent of whether the trial ever succeeds. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 450000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Spread Stretch.Cone.Run BitWork ForestMeter
variable {h n:ℕ}
noncomputable def axisLookup (h k:ℕ):=(3*shelfAxes h+1)*(k+1)+4
noncomputable def axisRadFee (h n k:ℕ):=let m:=allAxesCap h n
  axisLookup h k+((3*(n+4*h)+1)*(k+2)+m+m+4)+3
noncomputable def axisSiteFee (h n k:ℕ):=axisLookup h k+((3*allAxesCap h n+2)*(k+2)+k+4)+3
noncomputable def axisCountFee (h n k:ℕ):=axisLookup h k+(3*(allAxesCap h n+1)+1)+3
noncomputable def axisRawFee (h n k:ℕ):=axisRadFee h n k+halfWireBill (allAxesCap h n)+3
theorem savedFees (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (hr:rows.length≤n^2)
    (hz:z∈(storedSerial h (List.finRange n)).1) (t:TagTable z.2.key n) (base:z.2.key.Palette)
    (len:t.length≤n+4*h) (k:ℕ) (e:z.2.key.Cells) (x:z.2.key.Points (X:=Fin n)):
    let A:=(buildAxisRows rows o z t base k).1
    let r:=savedRad A k e x
    let m:=savedCount A k e
    let f:=savedFraction A k e x
    r.1.cap≤allAxesCap h n ∧ r.2≤axisRadFee h n k ∧ m.1≤allAxesCap h n ∧ m.2≤axisCountFee h n k ∧
      f.1.valid ∧ f.1.width≤allAxesCap h n+2 ∧ f.2≤axisRawFee h n k ∧
      ∀j≤m.1,(savedSite A (.inl o) k e j).2≤axisSiteFee h n k := by
  let b:=z.2.key;let A:=(buildAxisRows rows o z t base k).1;let xs:=b.points (List.finRange n)
  let a:=rowAxis rows o z t base e;let U:=allAxesCap h n;let desk:=axisFromRows A k e
  have E: desk.1=(freezeAxis a.1.2 xs k).1:=axisFromRows_eq ..
  have K:=axisFacts rows o z hr hz t base len e
  have R:∀u,(a.1.2.rad u).1.cap≤U:=fun u=>(K.2.2.1 u).1
  have X:xs.length≤n+4*h:=(listing_size _ (b.points_complete List.mem_finRange)
    (points_unique b _ (List.nodup_finRange n))).le.trans (by simpa only [Fintype.card_fin] using augmented_size b (Fin n))
  have L:A.length=b.standardWords.edges.length:=by simp only [A,b,buildAxisRows,wholeList_val,List.length_map]
  have HL:A.length≤shelfAxes h:=L.le.trans (Finset.le_sup (f:=fun a:Shape h=>a.standardWords.edges.length) (Finset.mem_univ b))
  have P:desk.2≤axisLookup h k:=by
    change (pegRead _ e A).2*(k+1)+4≤_
    have J:=(pegRead_work (⟨[],[]⟩:FrozenAxis (b.Points (X:=Fin n))) e A)
    unfold axisLookup;gcongr;exact J.trans (by gcongr)
  have RV:(desk.1.radialRead k x).1.cap≤U:=by rw [E,frozenRad_actual _ _ (b.points_complete List.mem_finRange)];exact R x
  have RC:(desk.1.radialRead k x).2≤(3*(n+4*h)+1)*(k+2)+U+U+4:=by
    rw [E];exact (frozenRad_cost _ _ (b.points_complete List.mem_finRange) k k U R x).trans (by gcongr)
  have SZ:desk.1.sites.length=a.1.1+1:=by rw [E,(freezeAxis_values ..).2,List.length_map,List.length_finRange]
  have m:(savedCount A k e).1=a.1.1:=by change (wireLength desk.1.sites).1-1=_;rw [(wireLength_eq _).1,SZ];omega
  have HC:(savedCount A k e).2≤axisCountFee h n k:=by
    change desk.2+(wireLength desk.1.sites).2+3≤_
    rw [(wireLength_eq _).2,SZ];unfold axisCountFee;gcongr;exact K.2.1
  have HR:(savedRad A k e x).2≤axisRadFee h n k:=Nat.add_le_add_right (Nat.add_le_add P RC) 3
  have HW:=halfWire_bounds (savedRad A k e x).1 U RV
  exact ⟨RV,HR,m.le.trans K.2.1,HC,HW.1,HW.2.1,Nat.add_le_add_right (Nat.add_le_add HR HW.2.2) 3,
    fun j hj=>Nat.add_le_add_right (Nat.add_le_add P ((frozenSite_cost desk.1 (.inl o) k j).trans
      (by have u:=hj.trans (m.le.trans K.2.1);gcongr))) 3⟩
theorem rail_bills_growth (h:ℕ) (k:ℕ→ℕ) (K:VisitGrowth id k):
    VisitGrowth id (fun n=>allAxesCap h n) ∧ VisitGrowth id (fun n=>axisRadFee h n (k n)) ∧
    VisitGrowth id (fun n=>axisSiteFee h n (k n)) ∧ VisitGrowth id (fun n=>axisRawFee h n (k n)) ∧
    VisitGrowth id (fun n=>axisCountFee h n (k n)) := by
  let c:=fun a:ℕ=>Growing.constant (s:=(id:ℕ→ℕ)) a
  let n:=Growing.source (id:ℕ→ℕ);let m:=n+c (4*h);let e:=4*m^2+5*m+12;let d:=c (10^6*h^2)*(c (highLevel h)*(4*n))
  let div:=(1+32*(2*d+4))+(2*(32*d)+4+m*(4*(32*d)+8)+2)+3
  let walk:=1+m*(((e+2*m+4)+2*(m^2)+5)+4)+5
  let travel:=1+m*walk+((1+32*(2*d+4))+(1+(32*d)*(2*(m+1)+4))+5)+div+2*(2*(m+1)+1)+9
  let span:=(m+1)+d+c (1000000*extent h)+2*m+(3*(m^2+2*m+6)+(2*m+1)+6)+travel+(e+2*(3*m+3)+6)
  let kk:Growing id:=⟨k,K⟩
  let lookup:=c (3*shelfAxes h+1)*(kk+1)+4
  let rad:=lookup+((3*m+1)*(kk+2)+span+span+4)+3
  let half:=(1+span*(25*(span+3)+4))+(1+span*(25*(span+3)+4))+65*((span+1)+(span+1)+1)+(span+1)+6
  exact ⟨span.bound,rad.bound,(lookup+((3*span+2)*(kk+2)+kk+4)+3).bound,(rad+half+3).bound,
    (lookup+(3*(span+1)+1)+3).bound⟩
#print axioms savedFees
#print axioms rail_bills_growth
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end
