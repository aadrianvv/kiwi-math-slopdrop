import KiwiLean.R412.SearchTapeStageFees
import KiwiLean.R412.SearchTapeStoredValid

/-! Uniform full cost of every semantically reachable clock level. The
new distance's reduced width follows from the separately proved common
grid for this very table; the unnormalized computation that produced
the table is still charged at its own, possibly much larger bounds. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 230000
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact Shifts.Exact PrivateGrid
variable {X I A:Type} [Fintype X] [DecidableEq X] {M t N m:ℕ}

def freshWidth (r w:ℕ):=3*(w+patchWidth r w)+2
def freshMetricFee (n r j M N w k:ℕ):=allAxisFee n j M (w+patchWidth r w)
  (k+oldLookup n k+patchBill n r w (splicedFee n (j+1) M N k))
def writtenMetricFee (n r j M N w k:ℕ):=
  (1+n^2*(freshMetricFee n r j M N w k+invBill (freshWidth r w)+8))+3*(n+1)^2+3
def lastDrawFee (n M t w k wm:ℕ):=
   1+t*(batchFee n M (w+wm+1) k (oldLookup n k) k+3)+(t+1)*(t+2)+3
def conclusionFee (n r j M N t w k wm:ℕ):=3*k+writtenMetricFee n r j M N w k+
  metricBill n (oldLookup n k) (wm+1)+k+lastDrawFee n M t w k wm+8

theorem LiveStep.metricFee (L:LiveStep X I M t) (Q:Kit X I M N m) (hm:0<M) (s:TapeStage X M)
    (h:ℕ) (hn:h≤N) (u:Kit.Deal X M t) (H:L.Fields Q hm s h u) (w k:ℕ) (P:L.Limits w k)
    (S:s.Dim L.xs.length h) (O:∀x y,(pageRead L.eq s.costs x y).1.width≤w)
    (col:List (Option (Cell X M)×SplitRows X M)) (len:col.length=L.pages.length) (dim:∀v∈col,v.2.Dim L.xs.length):
    (L.freshTable s h col).2≤writtenMetricFee L.xs.length L.names.length L.cells.length M N w k:=by
  let n:=L.xs.length;let r:=L.names.length;let j:=L.cells.length
  have lp:L.pages.length=j+1:=by simp [LiveStep.pages,j]
  let a:=w+patchWidth r w;let p:=k+oldLookup n k+patchBill n r w (splicedFee n (j+1) M N k)
  have old (x y):(pageRead L.eq s.costs x y).1.valid ∧ (pageRead L.eq s.costs x y).1.width≤a ∧
        (pageRead L.eq s.costs x y).2≤p:=by
    have B:=(pageRead_cost L.eq k P.eq s.costs x y).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ S.2.2) 1)
    exact ⟨H.old x y,(O x y).trans (Nat.le_add_right ..),B.trans (by change oldLookup n k≤p;dsimp only [p];omega)⟩
  have prf (x y):(L.profile x y).1.valid ∧ (L.profile x y).1.width≤a ∧ (L.profile x y).2≤p:=
    ⟨(H.profile x y).1,(P.profile x y).1.trans (Nat.le_add_right ..),(P.profile x y).2.trans (by dsimp only [p];omega)⟩
  have fld (i x):(L.bump s h col i x).1.valid ∧ (L.bump s h col i x).1.width≤a ∧ (L.bump s h col i x).2≤p:=by
    have U:=L.bump_fee Q hm s h hn u H w k P S O col len dim i x
    rw [lp] at U
    exact ⟨(H.bump_read col i x).1,U.1.trans (Nat.le_add_left ..),U.2.trans (Nat.le_add_left ..)⟩
  exact metricPage_fee L.xs _ (freshWidth r w) (freshMetricFee n r j M N w k) (fun x y=>
    layerWord_fee L.xs L.cells (pageRead L.eq s.costs) L.profile (L.bump s h col) a p old prf fld x y)

theorem LiveStep.complete_fee (L:LiveStep X I M t) (Q:Kit X I M N m) (hm:0<M) (s:TapeStage X M)
    (h:ℕ) (hn:h≤N) (u:Kit.Deal X M t) (H:L.Fields Q hm s h u) (w k wm:ℕ) (P:L.Limits w k)
    (S:s.Dim L.xs.length h) (O:∀x y,(pageRead L.eq s.costs x y).1.width≤w)
    (col:List (Option (Cell X M)×SplitRows X M)) (len:col.length=L.pages.length) (dim:∀v∈col,v.2.Dim L.xs.length)
    (next:∀x y,Adaptive.Short wm (Q.table (s.mean hm L.eq L.tag) h (wireColours col s.tree.root L.item L.tag) x y)) :
    (L.complete hm s h col).2≤conclusionFee L.xs.length L.names.length L.cells.length M N t w k wm:=by
  let n:=L.xs.length;let r:=L.names.length;let j:=L.cells.length
  let row:=L.freshTable s h col;let d:=pageRead L.eq row.1
  have rc:row.2≤writtenMetricFee n r j M N w k:=L.metricFee Q hm s h hn u H w k P S O col len dim
  have plen:row.1.length=n*n:=metricPage_count .. 
  have WC (x y:X):(d x y).1.width≤wm+1:=by
    have Z:=H.metric_read col x y;exact Z.1.2 _ (Z.2.symm ▸ (next x y).within)
  have RD (x y:X):(d x y).2≤oldLookup n k:=by have J:=pageRead_cost L.eq k P.eq row.1 x y;rwa [plen] at J
  have T:=metricWords_cost L.xs d (oldLookup n k) (wm+1) (by omega) RD WC
  have D:=firstBatch_fee hm L.xs s.tree.root L.eq L.tag L.small.1 L.fresh d (w+wm+1) k (oldLookup n k) k
    (P.small.1.trans (by omega)) P.fresh (fun x y=>⟨(WC x y).trans (by omega),RD x y⟩) P.eq P.tag
  let mq:=metricWords L.xs d
  change mq.2≤metricBill n (oldLookup n k) (wm+1) at T
  have c1:=P.theta.2;have c2:=P.cap.2;have c3:=P.scale.2;have c4:=P.small.2
  unfold LiveStep.complete;dsimp only;split
  · change L.theta.2+L.cap.2+L.scale.2+row.2+mq.2+L.small.2+
        (firstBatch hm L.xs s.tree.root L.eq L.tag L.small.1 L.fresh d).2+8≤conclusionFee n r j M N t w k wm
    change (firstBatch hm L.xs s.tree.root L.eq L.tag L.small.1 L.fresh d).2≤lastDrawFee n M t w k wm at D
    unfold conclusionFee;omega
  change _+_+_+row.2+mq.2+6≤conclusionFee n r j M N t w k wm
  unfold conclusionFee;omega

def layerFee (n j M t w k:ℕ):=layerReadBill n j w (k+oldLookup n k)+
  (1+(j+1)*((k+(1+t*(batchFee n M w k k k+3)+(t+1)*(t+2)+3)+3)+4))
def stageFee (n r M N t w k wm:ℕ):=layerFee n (M*n) M t w k+
  conclusionFee n r (M*n) M N t w k wm+6

theorem LiveStep.execute_fee (L:LiveStep X I M t) (Q:Kit X I M N m) (hm:0<M) (s:TapeStage X M)
    (h:ℕ) (hn:h≤N) (u:Kit.Deal X M t) (H:L.Fields Q hm s h u) (w k wm:ℕ) (P:L.Limits w k)
    (S:s.Dim L.xs.length h) (O:∀x y,(pageRead L.eq s.costs x y).1.width≤w)
    (next:∀c x y,Adaptive.Short wm (Q.table (s.mean hm L.eq L.tag) h c x y)) :
    (L.execute hm s h).2≤stageFee L.xs.length L.names.length M N t w k wm:=by
  let n:=L.xs.length;let r:=L.names.length;let j:=M*n
  have cnt:L.cells.length=j:=by simp [LiveStep.cells,List.length_product,j,n]
  have pc:L.pages.length=j+1:=by simp [LiveStep.pages,cnt]
  let old:=pageRead L.eq s.costs;let ck:=k+oldLookup n k
  have K:k≤ck:=Nat.le_add_right ..
  have A:=allowLayer_work L.xs L.cells L.width L.small old L.profile L.path w ck P.pos
    ⟨P.width.1,P.width.2.trans K⟩ ⟨P.small.1,P.small.2.trans K⟩
    (fun x y=>⟨O x y,((pageRead_cost L.eq k P.eq s.costs x y).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ S.2.2) 1)).trans (Nat.le_add_left ..)⟩)
    (fun x y=>⟨(P.profile x y).1,(P.profile x y).2.trans K⟩)
    (fun i x y=>⟨(P.path i x y).1,(P.path i x y).2.trans K⟩)
  let c:=colourPages hm L.xs s.tree.root L.eq L.tag L.pages L.bySlot L.colours L.byMetric
  have V (i) (x y:X):(L.byMetric i x y).1.width≤w ∧ (L.byMetric i x y).2≤k:=by
    cases i with | none=>exact P.profile .. | some i=>exact P.path ..
  have C:=colourPages_fee hm L.xs s.tree.root L.eq L.tag L.pages L.bySlot L.colours L.byMetric w k k k
    (fun i _=>P.bySlot i) (fun i _=>P.colours i) (fun i _=>V i) P.eq P.tag
  rw [cnt] at A;rw [pc] at C
  let pre:=allowLayer L.xs L.cells L.width L.small old L.profile L.path
  have AC:pre.2+c.2≤layerFee n j M t w k:=Nat.add_le_add A C
  change (show Guarded (TapeStage X M) × ℕ from
    if pre.1 then
      match c.1 with
      | none => (none,pre.2+c.2+4)
      | some col => let v:=L.complete hm s h col;(v.1,pre.2+c.2+v.2+4)
    else (some none,pre.2+3)).2≤_
  split
  · cases e:c.1 with
    | none=>dsimp only;unfold stageFee;change _≤layerFee n j M t w k+_+6;omega
    | some col=>
      obtain ⟨len,dim⟩:=colourPages_dim hm L.xs s.tree.root L.eq L.tag L.pages L.bySlot L.colours L.byMetric col e
      have F:=L.complete_fee Q hm s h hn u H w k wm P S O col len dim (next _)
      rw [cnt] at F
      have F':(L.complete hm s h col).2≤conclusionFee n r j M N t w k wm:=F
      exact (Nat.add_le_add_right (Nat.add_le_add AC F') 4).trans (Nat.add_le_add_left (by decide : 4≤6) _)
  change pre.2+3≤layerFee n j M t w k+_+6;omega

#print axioms LiveStep.metricFee
#print axioms LiveStep.complete_fee
#print axioms LiveStep.execute_fee
end KiwiLean.R412.BitWork
