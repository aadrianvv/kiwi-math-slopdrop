import KiwiLean.R412.SearchMetadataAxisBuild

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
  have peg:z.2.pegs.length=Fintype.card b.Nodes:=(true_word_sizes h _ z hz).1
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
