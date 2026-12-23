import KiwiLean.R412.SearchMetadataRailStore
import KiwiLean.R412.SearchStaticRawAxis
import KiwiLean.R412.SearchRawOutput
import KiwiLean.R412.SearchMetadataFraction
import KiwiLean.R412.SearchRawClockTable
import KiwiLean.R412.SearchStaticValidationCore
import KiwiLean.R412.SearchStaticTollAlgebra
section
/-! ## SearchMetadataAxisRows -/
/-! Physical frozen rail fields for any actual (not necessarily successful)
accepted decoration: build once, then read the literal arrays. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 450000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Spread Stretch.Cone.Run ForestMeter
variable {h n:ℕ}
noncomputable def buildAxisRows (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (t:TagTable z.2.key n)
    (base:z.2.key.Palette) (k:ℕ) :=
  let b:=z.2.key
  wholeList (fun e:b.Cells=>let a:=rowAxis rows o z t base e
                            let v:=freezeAxis a.1.2 (b.points (List.finRange n)) k
                            (v.1,a.2+v.2+4)) b.standardWords.edges
def axisFromRows {X E:Type} [DecidableEq E] (as:List (E×FrozenAxis X)) (k:ℕ) (e:E) :=
  let v:=pegRead (⟨[],[]⟩:FrozenAxis X) e as
  (v.1,v.2*(k+1)+4)
theorem axisFromRows_eq (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (t:TagTable z.2.key n)
    (base:z.2.key.Palette) (k u:ℕ) (e:z.2.key.Cells) :
    (axisFromRows (buildAxisRows rows o z t base k).1 u e).1=
      (freezeAxis (rowAxis rows o z t base e).1.2 (z.2.key.points (List.finRange n)) k).1 := by
  unfold buildAxisRows axisFromRows
  rw [wholeList_val]
  exact pegRead_on _ _ _ e (z.2.key.standardWords_covers e)
def savedRad {X E:Type} [DecidableEq E] [DecidableEq X] (as:List (E×FrozenAxis X)) (k:ℕ) (e:E) (x:X) :=
  let q:=axisFromRows as k e;let y:=q.1.radialRead k x
  (y.1,q.2+y.2+3)
def savedSite {X E:Type} [DecidableEq E] (as:List (E×FrozenAxis X)) (o:X) (k:ℕ) (e:E) (j:ℕ) :=
  let q:=axisFromRows as k e;let y:=q.1.siteRead o k j
  (y.1,q.2+y.2+3)
theorem savedRad_exact (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (t:TagTable z.2.key n)
    (base:z.2.key.Palette) (w:z.2.key.PreparedRow (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val)
    (T:∀x,(readTagAt z.2.key t base x).1=w.tag x) (k:ℕ) (e:z.2.key.Cells) (x:z.2.key.Points (X:=Fin n)):
    (savedRad (buildAxisRows rows o z t base k).1 k e x).1.read=w.feed e x := by
  unfold savedRad
  rw [axisFromRows_eq,frozenRad_actual _ _ (z.2.key.points_complete List.mem_finRange),rowAxis_radial,funext T]
  rfl
theorem savedSite_exact (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (t:TagTable z.2.key n)
    (base:z.2.key.Palette) (w:z.2.key.PreparedRow (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val)
    (T:∀x,(readTagAt z.2.key t base x).1=w.tag x) (k:ℕ) (i:w.Pins) :
    (savedSite (buildAxisRows rows o z t base k).1 (.inl o) k i.1 i.2.val).1=w.rowMark i := by
  let a:=rowAxis rows o z t base i.1
  have E:a.1.1=z.2.key.rowSteps (edgeVal (rowEdge rows)) (clues o z.2) z.1.val w.tag i.1:=
    (rowAxis_count rows o z t base i.1).trans (by rw [funext T])
  let j:Fin (a.1.1+1):=i.2.cast (congrArg (·+1) E.symm)
  unfold savedSite
  rw [axisFromRows_eq]
  change ((freezeAxis a.1.2 _ k).1.siteRead (.inl o) k j.val).1=_
  rw [frozenSite_actual,rowAxis_site,funext T]
  rfl
#print axioms savedRad_exact
#print axioms savedSite_exact
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end

section
/-! ## SearchMetadataRailHeads -/
/-! Read count, raw signed half-coordinate and true last site from the
already-frozen rail. Even a bad prepared guess has the exact last site
used by Tables.right (no unstated last-site-is-endpoint assumption). -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 320000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Spread Stretch.Cone.Run BitWork ForestMeter
variable {X E:Type} [DecidableEq E]
def wireLength : List X→ℕ×ℕ
  | []=>(0,1)
  | _::r=>let v:=wireLength r;(v.1+1,v.2+3)
theorem wireLength_eq (l:List X): (wireLength l).1=l.length ∧ (wireLength l).2=3*l.length+1 := by
  induction l with
  | nil=>simp [wireLength]
  | cons a r ih=>simp only [wireLength,List.length_cons,ih.1,ih.2];omega
def savedCount (as:List (E×FrozenAxis X)) (k:ℕ) (e:E) :=
  let q:=axisFromRows as k e;let y:=wireLength q.1.sites
  (y.1-1,q.2+y.2+3)
def savedFraction [DecidableEq X] (as:List (E×FrozenAxis X)) (k:ℕ) (e:E) (x:X) :=
  let v:=savedRad as k e x;let s:=halfWire v.1;(s.1,v.2+s.2+3)
def savedRight (as:List (E×FrozenAxis X)) (o:X) (k:ℕ) (e:E) :=
  let n:=savedCount as k e;let y:=savedSite as o k e n.1
  (y.1,n.2+y.2+3)
variable {h n:ℕ} (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (t:TagTable z.2.key n)
    (base:z.2.key.Palette) (w:z.2.key.PreparedRow (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val)
    (T:∀x,(readTagAt z.2.key t base x).1=w.tag x)
include T in
theorem savedCount_exact (k:ℕ) (e:z.2.key.Cells) :
    (savedCount (buildAxisRows rows o z t base k).1 k e).1=
      z.2.key.rowSteps (edgeVal (rowEdge rows)) (clues o z.2) z.1.val w.tag e := by
  change (wireLength (axisFromRows _ k e).1.sites).1-1=_
  rw [(wireLength_eq _).1,axisFromRows_eq,(freezeAxis_values ..).2,List.length_map,List.length_finRange,
    Nat.add_sub_cancel,rowAxis_count,funext T]
include T in
theorem savedFraction_exact (k:ℕ) (e:z.2.key.Cells) (x:z.2.key.Points (X:=Fin n)):
    (savedFraction (buildAxisRows rows o z t base k).1 k e x).1.read=w.feed e x :=
  (halfWire_read _).trans (savedRad_exact rows o z t base w T k e x)
include T in
theorem savedRight_exact (k:ℕ) (e:z.2.key.Cells) :
    (savedRight (buildAxisRows rows o z t base k).1 (.inl o) k e).1=
      (z.2.key.rowRuler (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val w.tag e).sites (Fin.last _) := by
  change (savedSite _ _ _ _ (savedCount _ _ _).1).1=_
  rw [savedCount_exact rows o z t base w T]
  exact savedSite_exact rows o z t base w T k ⟨e,Fin.last _⟩
#print axioms savedCount_exact
#print axioms savedRight_exact
#print axioms savedFraction_exact
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end

section
/-! ## SearchMetadataAxisCost -/
/-! Close the finite fee assumptions for all stored rail marks. The only
inputs are true row stream membership and the actual length of its tag desk,
not a semantic promise about the candidate. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 450000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Spread Stretch.Cone.Run ForestMeter
variable {h n:ℕ}
def allAxesCap (h n:ℕ):=let m:=n+4*h;assembledCap h m (edgeToll m) (highD h n) m
def allAxesFee (h n:ℕ):=let m:=n+4*h;assembleFee m (edgeToll m) (highD h n) m
theorem axisFacts (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (hr:rows.length≤n^2)
    (hz:z∈(storedSerial h (List.finRange n)).1) (t:TagTable z.2.key n) (base:z.2.key.Palette)
    (len:t.length≤n+4*h) (a:z.2.key.Cells) :
    let q:=rowAxis rows o z t base a
    q.2≤allAxesFee h n ∧ q.1.1≤allAxesCap h n ∧ (∀x,(q.1.2.rad x).1.cap≤allAxesCap h n ∧
      (q.1.2.rad x).2≤allAxesCap h n) ∧ ∀j,(q.1.2.site j).2≤allAxesCap h n := by
  let b:=z.2.key;let m:=Fintype.card (b.Points (X:=Fin n));let M:=n+4*h;let xs:=b.points (List.finRange n)
  let d:=distanceUnit h b.level.val z.1.val;let e:=hairProbe rows z.2.pegs o;let c:=edgeToll m
  have full:∀x,x∈xs:=b.points_complete List.mem_finRange
  have size:xs.length=m:=listing_size _ full (points_unique b _ (List.nodup_finRange n))
  have card:m=n+Fintype.card b.Nodes:=by change Fintype.card (Fin n⊕b.Nodes)=_;rw [Fintype.card_sum,Fintype.card_fin]
  have up:m≤M:=by simpa only [Fintype.card_fin] using augmented_size b (Fin n)
  have peg:= (true_word_sizes h _ z hz).1
  have eh:∀x y,(e x y).2≤c:=hairProbe_work rows z.2.pegs o m
    (hr.trans (Nat.pow_le_pow_left (by omega) _)) (le_trans peg.le (by omega))
  have DD:z.1.val≤4*n:=by have J:=z.1.isLt;change _<4*Fintype.card (Fin n)+1 at J;simpa only [Fintype.card_fin] using Nat.le_of_lt_succ J
  have dd:d≤highD h n:=by
    have H:growth h^b.level.val≤highLevel h:=Finset.le_sup (f:=fun a:Shape h=>growth h^a.level.val) (Finset.mem_univ _)
    dsimp [d,distanceUnit,highD];gcongr
  have Z:=assemble_cost b a e c (searchRadius h b.level.val z.1.val) d xs full size eh t base
  let A:=assembledCap h m c d t.length
  have U:A≤allAxesCap h n:=by dsimp only [A,c,allAxesCap,assembledCap,travelCost,walkStep,intervalTicks,edgeToll];gcongr
  have B:assembleFee m c d t.length≤allAxesFee h n:=by
    dsimp only [allAxesFee,assembleFee,buildRailCost,StoredHalo.bill,intervalTicks,c,edgeToll];gcongr
  exact ⟨Z.1.trans B,Z.2.ranks.trans U,fun x=>⟨(Z.2.rad x).1.trans U,(Z.2.rad x).2.trans U⟩,
    fun j=>(Z.2.site j).trans U⟩
theorem fullAxisFee (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (hr:rows.length≤n^2)
    (hz:z∈(storedSerial h (List.finRange n)).1) (t:TagTable z.2.key n) (base:z.2.key.Palette)
    (len:t.length≤n+4*h) (k:ℕ):
    (buildAxisRows rows o z t base k).2≤1+shelfAxes h*(allAxesFee h n+
      freezeFee (allAxesCap h n) (n+4*h) k (allAxesCap h n)+4+4) := by
  let b:=z.2.key;let X:=b.points (List.finRange n);let M:=allAxesCap h n
  let fee:=allAxesFee h n+freezeFee M (n+4*h) k M+4
  have Xle:X.length≤n+4*h := (listing_size _ (b.points_complete List.mem_finRange)
    (points_unique b _ (List.nodup_finRange n))).le.trans (by simpa only [Fintype.card_fin] using augmented_size b (Fin n))
  let f:=fun a:b.Cells=>let p:=rowAxis rows o z t base a;let u:=freezeAxis p.1.2 X k;(u.1,p.2+u.2+4)
  have P (a:b.Cells): (f a).2≤fee:=by
    let A:=rowAxis rows o z t base a
    have F:=axisFacts rows o z hr hz t base len a
    have B:=freezeAxis_cost A.1.2 X k M F.2.2.1 F.2.2.2
    have H:freezeFee A.1.1 X.length k M≤freezeFee M (n+4*h) k M:=by unfold freezeFee;gcongr <;>exact F.2.1
    exact Nat.add_le_add_right (Nat.add_le_add F.1 (B.trans H)) 4
  have E:b.standardWords.edges.length≤shelfAxes h:=Finset.le_sup (f:=fun q:Shape h=>q.standardWords.edges.length) (Finset.mem_univ b)
  exact (wholeList_work f b.standardWords.edges fee (fun a _=>P a)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ E) 1)
#print axioms axisFacts
#print axioms fullAxisFee
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end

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
def axisLookup (h k:ℕ):=(3*shelfAxes h+1)*(k+1)+4
def axisRadFee (h n k:ℕ):=let m:=allAxesCap h n
  axisLookup h k+((3*(n+4*h)+1)*(k+2)+m+m+4)+3
def axisSiteFee (h n k:ℕ):=axisLookup h k+((3*allAxesCap h n+2)*(k+2)+k+4)+3
def axisCountFee (h n k:ℕ):=axisLookup h k+(3*(allAxesCap h n+1)+1)+3
def axisRawFee (h n k:ℕ):=axisRadFee h n k+halfWireBill (allAxesCap h n)+3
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
  have L:A.length=b.standardWords.edges.length:=by simp only [A,buildAxisRows,wholeList_val,List.length_map]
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
