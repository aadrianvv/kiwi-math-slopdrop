import KiwiLean.R412.SearchStaticPortLimits
import KiwiLean.R412.SearchStaticObserverCharge
import KiwiLean.R412.SearchStaticAcceptedDesk
import KiwiLean.R412.SearchStaticObserverBudget
import KiwiLean.R412.SearchStaticPayloadBank
import KiwiLean.R412.SearchStaticRailInventory
import KiwiLean.R412.SearchStaticCountRails
/-! Remove every per-observation budget assumption for genuine accepted
candidates, with the same bound on every admissible source and distortion.
This includes the cost of recomputing a whole rank map on every LP read. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 550000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter Spread
variable {h n:ℕ}
theorem cash_bounds (z:SerialCell h (Fin n)) :
    let b:=z.2.key;let u:=distanceCash h b.level.val z.1.val
    u.1≤highD h n ∧ (rangeCash h u).2≤rangeBill h n := by
  intro b u
  have E:growth h^b.level.val≤highLevel h:=Finset.le_sup (f:=fun a:Shape h=>growth h^a.level.val) (Finset.mem_univ _)
  have D:z.1.val≤4*n:=by have J:=z.1.isLt;change _<4*Fintype.card (Fin n)+1 at J;simpa only [Fintype.card_fin] using Nat.le_of_lt_succ J
  have P:u.1≤highD h n:=by rw [distanceCash_val];unfold distanceUnit highD;gcongr
  refine ⟨P,?_⟩
  simp only [u,rangeCash,distanceCash,(unaryMul_val ..).1,(unaryMul_val ..).2,rangeBill,highD];gcongr
variable (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n))
  (w:z.2.key.PreparedRow (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val)
  (t:TagTable z.2.key n) (base:z.2.key.Palette) (tag:∀x,(readTagAt z.2.key t base x).1=w.tag x)
  (d:ℕ) (C:w.GroundCaps (readNameCounts rows o z w t base tag) d)
theorem real_observer_inputs (hits:List (SerialHit h (Fin n))) (hr:rows.length≤n^2)
    (hz:z∈(storedSerial h (List.finRange n)).1) (len:t.length≤n+4*h)
    (G:SimpleGraph (Fin n)) (g:Represents (edgeVal (rowEdge rows)) G) (hg:G.Connected) (hn:2≤n)
    (F:hits=rowExpected (edgeVal (rowEdge rows)) (List.finRange n) o z) :
    w.InputBounds (actualDesk rows o z w t base tag d C hits).1 (sourceObsCap h n d) := by
  let b:=z.2.key;let v:=(actualDesk rows o z w t base tag d C hits).1
  let q:=readNameCounts rows o z w t base tag;let cache:=w.groundCache q d C
  let m:=Shape.PreparedRow.count (b:=b) (X:=Fin n);let M:=n+4*h;let cap:=sourceObsCap h n d
  have card:m=n+Fintype.card b.Nodes:=by change Fintype.card (Fin n⊕b.Nodes)=_;rw [Fintype.card_sum,Fintype.card_fin]
  have up:m≤M:=by simpa only [Fintype.card_fin] using augmented_size b (Fin n)
  have full:=b.points_complete (X:=Fin n) List.mem_finRange
  have size:(b.points (List.finRange n)).length=m:=listing_size _ full (points_unique b _ (List.nodup_finRange n))
  have sq:m^2≤M^2:=Nat.pow_le_pow_left up _
  have lim:=all_port_limits h n d
  have V:=actualDesk_val rows o z w t base tag d C hits G g hg hn F
  have Z:=cash_bounds z
  have carry (j:Shape.PreparedRow.TreeId (b:=b) (X:=Fin n)) := Shape.PreparedRow.baked_bounds (b:=b)
    (g:=edgeVal (rowEdge rows)) (c:=clues o z.2) o List.mem_finRange j
  let j0:Shape.PreparedRow.TreeId (b:=b) (X:=Fin n):=⟨0,Nat.pow_pos (show 0<m by omega)⟩
  have em:edgeToll m≤edgeToll M:=by unfold edgeToll;gcongr
  have peg:z.2.pegs.length=Fintype.card b.Nodes:=(true_word_sizes h _ z hz).1
  have GH:=hairProbe_work rows z.2.pegs o m (hr.trans (Nat.pow_le_pow_left (by omega) _)) (le_trans peg.le (by omega))
  have rails:=fun a=>row_field_inventory rows o z hr hz t base a len
  change w.InputBounds v cap;constructor
  · exact lim.width
  · exact Z.1.trans lim.step
  · exact Z.2.trans lim.range
  · have L:=cache.label_size;exact ((Nat.le_add_right ..).trans L).trans lim.labels
  · exact size.le.trans (up.trans lim.vertices)
  · exact C.nodes.trans lim.width
  · exact C.edges.trans lim.width
  · exact lim.routes
  · intro x y;exact (GH x y).trans (em.trans lim.adjacency)
  · intro x;have P:=pegRead_work (base,0) x t
    change (pegRead _ _ _).2+2≤cap
    exact (Nat.add_le_add_right P 2).trans ((show 3*t.length+1+2≤3*M+3 by omega).trans lim.tags)
  · intro e x;exact ((rails e).1 x).1.trans lim.rails
  · intro e x;exact ((rails e).1 x).2.trans lim.rails
  · intro j;exact (recomputeMark_fee rows o z w t base tag j _ (rails j.1).2).trans lim.rails
  · rw [show v.src=_ from V.source,(carry j0).1,size];exact sq.trans lim.pairs
  · intro i;rw [show (v.trees i).1=_ from V.trees i,(carry i).2.1,size];exact sq.trans lim.pairs
  · intro x y;rw [show v.src=_ from V.source];exact ((carry j0).2.2 x y).1.trans (up.trans lim.vertices)
  · intro i x y;rw [show (v.trees i).1=_ from V.trees i];exact ((carry i).2.2 x y).2.trans (up.trans lim.vertices)
  · intro j;apply (payload_read_fee rows o z hits (Executable.stock h).shape.length d j).trans
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right (d+2) (Nat.add_le_add_right (Nat.mul_le_mul_left 3 sq) 1)) 2).trans lim.trees
#print axioms real_observer_inputs
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
