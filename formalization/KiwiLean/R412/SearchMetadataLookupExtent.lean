import KiwiLean.R412.SearchMetadataOrdinalFees
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 140000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive BitWork ForestMeter
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {b:Shape h}
  {p:Placement H b} {scr:b.Script} {I C:Type}
namespace Snapshot
variable (s:Snapshot b I C p scr n) (d:OrdinalPage (b.Points (X:=Fin n)) I b.Cells)
structure LookupExtent (t:ℕ) : Prop where
  x:d.xs.data.length≤t
  i:d.ls.data.length≤t
  e:d.es.data.length≤t
  k:s.width≤t
  tags:s.tags.length≤t
  labels:s.labels.bits.length≤t
  point:s.labels.point.length≤t
  frozen:s.guards.frozen.length≤t
  aux:s.guards.aux.length≤t
  port:s.sockets.port.length≤t
  source:s.source.length≤t
  reach:∀x y,ForestRead.read s.source x y≤t
def fieldFee (t:ℕ):=let g:=fetchFee t t;let l:=1+t*(t+6)+4;let c:=(3*t+4)*(t+1)+7
  g+g+c+l+t*(2*t+5)+t+t+32
structure LookupFees (K:s.Keys) (t f:ℕ) : Prop where
  tag:∀x,(s.ordinalTag d x).2+s.width+4≤f
  forbid:∀e x,(s.ordinalForbidden d e x).2≤f
  aux:∀x,(s.ordinalAux d x).2≤f
  anchor:∀i,(s.ordinalAnchor K d i).2≤f
  active:∀i,(s.ordinalActive K d i).2≤f
  point:∀i x,(s.ordinalPoint K d i x).2≤f
  port:∀e x,(planPort d.xs d.es s.width s.sockets e x).2≤f
  dist:∀x y,(planDist d.xs s.width s.source x y).1≤t
  distFee:∀x y,(planDist d.xs s.width s.source x y).2≤f
private theorem getLE {c k t:ℕ} (C:c≤t) (K:k≤t):fetchFee c k≤fetchFee t t:=by unfold fetchFee;gcongr
private theorem nearCaps (t:ℕ):
    let G:=fetchFee t t;let P:=(3*t+4)*(t+1)+7;let L:=1+t*(t+6)+4
    (G+P+4+t+4≤fieldFee t) ∧ (G+G+P+4≤fieldFee t) ∧ (G+L+3≤fieldFee t) ∧
    (G+(t+3)+L+4≤fieldFee t) ∧ (G+P+3≤fieldFee t) ∧
    G+G+(t*(2*t+5)+t+3)+4≤fieldFee t:=by dsimp only [fieldFee];omega
open scoped Classical in
theorem lookupFees [Nonempty b.Cells] (K:s.Keys) (t:ℕ) (Q:s.LookupExtent d t):s.LookupFees d K t (fieldFee t):=by
  let e:=d.es.equiv.symm (Classical.choice (inferInstance : Nonempty b.Cells))
  have X:=getLE Q.x Q.k;have E:=getLE Q.e Q.k;have I:=getLE Q.i Q.k
  let P:=(3*t+4)*(t+1)+7;let L:=1+t*(t+6)+4
  have flag {n:ℕ} (N:n≤t): (3*n+1)*(s.width+1)+4≤P:=by
    dsimp only [P]
    exact Nat.add_le_add (Nat.mul_le_mul (by omega : 3*n+1≤3*t+4) (Nat.add_le_add_right Q.k 1)) (by decide)
  have F {n:ℕ} (N:n≤t):(3*n+1)*(s.width+1)+3≤P:=by have J:=flag N;omega
  have cap:=nearCaps t
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    have H:=(s.chartWire_fees d e x).1
    have S:(3*s.tags.length+1+2)*(s.width+1)≤P:=by
      dsimp only [P]
      have J:=Q.tags
      have A:3*s.tags.length+1+2≤3*t+4:=by omega
      exact (Nat.mul_le_mul A (Nat.add_le_add_right Q.k 1)).trans (Nat.le_add_right _ 7)
    exact (by have W:=Q.k;omega : _≤fetchFee t t+P+4+t+4).trans cap.1
  · intro e x;exact ((s.chartWire_fees d e x).2.1.trans
      (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add X E) (F Q.frozen)) 4)).trans cap.2.1
  · intro x;have J:=Q.aux;have W:=Q.k
    have H:s.guards.aux.length*(s.width+3+3)+2≤L:=by dsimp only [L];nlinarith only [Nat.mul_le_mul J (Nat.add_le_add_right W 6)]
    exact ((s.chartWire_fees d e x).2.2.trans (Nat.add_le_add_right (Nat.add_le_add X H) 3)).trans cap.2.2.1
  · intro i
    have A:1+d.xs.data.length*(s.width+4)+3≤L:=by dsimp only [L];have X:=Q.x;have W:=Q.k;gcongr <;> omega
    exact ((s.ordinalAnchor_fee K d i).trans (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add I (Nat.add_le_add_right Q.k 3)) A) 4)).trans cap.2.2.2.1
  · intro i;exact ((s.ordinalActiveFee K d i).trans (Nat.add_le_add_right (Nat.add_le_add I (F Q.labels)) 3)).trans cap.2.2.2.2.1
  · intro i x;exact ((s.ordinalPointFee K d i x).trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add I X) (F Q.point)) 4)).trans cap.2.1
  · intro e x;exact ((planPortFee d.xs d.es s.width s.sockets e x).trans
      (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add X E) (flag Q.port)) 4)).trans cap.2.1
  · intro x y;exact ((planDist_spec d.xs s.width s.source t Q.reach x y).1.le).trans (Q.reach _ _)
  · intro x y
    have D:s.source.length*(2*s.width+5)+t+3≤t*(2*t+5)+t+3:=by have S:=Q.source;have K:=Q.k;gcongr
    exact ((planDist_spec d.xs s.width s.source t Q.reach x y).2.trans
      (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add X X) D) 4)).trans cap.2.2.2.2.2
#print axioms lookupFees
end Snapshot
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end
