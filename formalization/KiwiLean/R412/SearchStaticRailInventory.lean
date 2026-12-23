import KiwiLean.R412.SearchStaticValidationCore
import KiwiLean.R412.SearchStaticRailRead
/-! ## SearchStaticFieldInventory -/
section
/-! Simultaneous costs of actual raw rail recomputation at every vertex
and every site, including every false shape and seam. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Markers Adaptive Spread Stretch.Cone.Run ForestMeter
variable {h n:ℕ}
private theorem cap_inside (p:ℕ) : p≤axisTicks p := by
  let k:=3000*(p+1)
  change p≤8*(p+1)^2+(9*p+21)+(2*k+3)+2*(p*(2*k+5)+1)+(p*(k+2)+2)+_+30
  omega
private theorem bounded_read {f c a p q:ℕ} (H:f≤p) (K:c≤q) (C:a≤c) : f+a+4≤p+q+8 := by omega
private theorem bounded_cap {a c p q:ℕ} (C:a≤c) (K:c≤q) : a≤p+q+8 := by omega
theorem row_field_inventory (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (hr:rows.length≤n^2)
    (hz:z∈(storedSerial h (List.finRange n)).1) (t:TagTable z.2.key n) (base:z.2.key.Palette) (a:z.2.key.Cells)
    (len:t.length≤n+4*h) : let u:=rowAxis rows o z t base a;let f:=localFee h n+5
    (∀x,(recomputeRadial rows o z t base a x).1.cap≤f ∧ (recomputeRadial rows o z t base a x).2≤f) ∧
    ∀j,u.2+(u.1.2.site j).2+4≤f := by
  dsimp only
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
  let cap:=assembledCap h m c d t.length
  have U:cap≤assembledCap h M (edgeToll M) (highD h n) M:=by
    dsimp only [cap,c,assembledCap,travelCost,walkStep,intervalTicks,edgeToll];gcongr
  have B:assembleFee m c d t.length≤assembleFee M (edgeToll M) (highD h n) M:=by
    dsimp only [assembleFee,buildRailCost,StoredHalo.bill,intervalTicks,c,edgeToll];gcongr
  let big:=assembledCap h M (edgeToll M) (highD h n) M
  have K:big≤axisTicks big:=cap_inside big
  let u:=rowAxis rows o z t base a
  have F:u.2≤assembleFee M (edgeToll M) (highD h n) M:=Z.1.trans B
  have C:cap≤axisTicks big:=U.trans K
  let fee:=assembleFee M (edgeToll M) (highD h n) M
  change u.2≤fee at F
  have fullFee:localFee h n+5=fee+axisTicks big+8:=rfl
  constructor
  · intro x
    have P:(u.1.2.rad x).1.cap≤cap ∧ (u.1.2.rad x).2≤cap:=Z.2.rad x
    change (u.1.2.rad x).1.cap≤localFee h n+5 ∧ u.2+(u.1.2.rad x).2+4≤localFee h n+5
    rw [fullFee];exact ⟨bounded_cap P.1 C,bounded_read F C P.2⟩
  · intro j
    have P:(u.1.2.site j).2≤cap:=Z.2.site j
    change u.2+(u.1.2.site j).2+4≤localFee h n+5
    rw [fullFee];exact bounded_read F C P
#print axioms row_field_inventory
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end
