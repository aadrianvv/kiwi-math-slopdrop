import KiwiLean.R412.SearchMetadataOrdinalForms
import KiwiLean.R412.SearchMetadataDrawing
/-! All variable-domain Blueprint fields come from stored, paid source
and edge name maps, the actual BFS cells, and the original socket/rule
desks. Lists are renamed by a paid traversal in their supplied order,
including repeated names. -/
set_option autoImplicit false
set_option synthInstance.maxSize 6144
set_option maxHeartbeats 420000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive ForestMeter
open scoped Classical
noncomputable section
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {b:Shape h}
  {p:Placement H b} (xs:FinBook (b.Points (X:=Fin n))) (es:FinBook b.Cells) (k:ℕ)
def planDist (s:ForestRead.Store (b.Points (X:=Fin n))) (x y:xs.Id) :=
  let v:=xs.fetch k x;let w:=xs.fetch k y;let d:=distCell s k v.1 w.1;(d.1,v.2+w.2+d.2+4)
def planPort (s:p.SocketDeck) (e:es.Id) (x:xs.Id) :=
  let v:=xs.fetch k x;let w:=es.fetch k e;let r:=p.printedPort s k w.1 v.1;(r.1,v.2+w.2+r.2+4)
def planClosed (s:p.SocketDeck) (e:es.Id) :=
  let w:=es.fetch k e;let r:=p.printedCovered s k w.1;(r.1,w.2+r.2+3)
def planTip (s:List (b.Cells×Option (b.Nodes×b.Nodes))) (origin:Fin n) (dst:Bool) (e:es.Id) :=
  let w:=es.fetch k e;let r:=b.endpoint s origin k dst w.1;let q:=xs.locate k r.1;(q.1,w.2+r.2+q.2+5)
def planRows {A:Type} [DecidableEq A] (keys:FinBook A) (k:ℕ) (rows:List A) :=
  writeRows k (keys.locate k) rows
theorem planRows_spec {A:Type} [DecidableEq A] (keys:FinBook A) (k:ℕ) (rows:List A):
    (planRows keys k rows).1=rows.map keys.equiv.symm ∧
    (planRows keys k rows).2≤writeCost k rows.length (1+keys.data.length*(k+4)+3) := by
  exact ⟨(writeRows_val ..).trans (List.map_congr_left fun a _=>(keys.locate_spec k a).1),
    writeRows_fee k (keys.locate k) rows _ (fun i _=>(keys.locate_spec k i).2)⟩
theorem planDist_spec (s:ForestRead.Store (b.Points (X:=Fin n))) (w:ℕ) (W:∀x y,ForestRead.read s x y≤w) (x y:xs.Id):
    (planDist xs k s x y).1=ForestRead.read s (xs.equiv x) (xs.equiv y) ∧
    (planDist xs k s x y).2≤((3*xs.data.length+2)*(k+1)+k+3)+((3*xs.data.length+2)*(k+1)+k+3)+
      (s.length*(2*k+5)+w+3)+4 := by
  refine ⟨by simp only [planDist,distCell_val,(xs.fetch_spec ..).1],?_⟩
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (xs.fetch_spec ..).2 (xs.fetch_spec ..).2)
    (distCell_work s k w W _ _)) 4
omit [Fintype V] [Fintype E] in
theorem socketPort_fees (s:p.SocketDeck) (e:b.Cells) (x:b.Points (X:=Fin n)):
    (p.printedPort s k e x).2≤(3*s.port.length+1)*(k+1)+4 ∧
    (p.printedCovered s k e).2≤(3*s.closed.length+1)*(k+1)+4 := by
  refine ⟨?_,Nat.add_le_add_right (Nat.mul_le_mul_right _ (pegRead_work none e s.closed)) 4⟩
  cases x with
  | inl z=>change 2≤_;omega
  | inr v=>exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (pegRead_work none (e,v) s.port)) 4
omit [Fintype V] [Fintype E] in
theorem planPort_val (s:p.SocketDeck) (e:es.Id) (x:xs.Id):
    (planPort xs es k s e x).1=(p.printedPort s k (es.equiv e) (xs.equiv x)).1 := by
  simp only [planPort,(xs.fetch_spec ..).1,(es.fetch_spec ..).1]
omit [Fintype V] [Fintype E] in
theorem planClosed_val (s:p.SocketDeck) (e:es.Id):
    (planClosed es k s e).1=(p.printedCovered s k (es.equiv e)).1 := by
  simp only [planClosed,(es.fetch_spec ..).1]
theorem planTip_read (o:Fin n) (e:es.Id):
    (planTip xs es k b.ruleEnds o false e).1=xs.equiv.symm (.inr (b.ruledFrom (es.equiv e))) ∧
    (planTip xs es k b.ruleEnds o true e).1=xs.equiv.symm (.inr (b.ruledTo (es.equiv e))) := by
  simp only [planTip,(xs.locate_spec ..).1,(es.fetch_spec ..).1,(b.endpoint_reads ..).1,(b.endpoint_reads ..).2,and_self]
theorem planTip_fee (s:List (b.Cells×Option (b.Nodes×b.Nodes))) (o:Fin n) (dst:Bool) (e:es.Id):
    (planTip xs es k s o dst e).2≤((3*es.data.length+2)*(k+1)+k+3)+((3*s.length+1)*(k+1)+5)+
      (1+xs.data.length*(k+4)+3)+5 := by
  have E:(b.endpoint s o k dst (es.fetch k e).1).2≤(3*s.length+1)*(k+1)+5:=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (pegRead_work none _ s)) 5
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (es.fetch_spec ..).2 E) (xs.locate_spec ..).2) 5
#print axioms planRows_spec
#print axioms planDist_spec
#print axioms socketPort_fees
#print axioms planTip_read
#print axioms planTip_fee
end
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
