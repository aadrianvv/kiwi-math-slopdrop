import KiwiLean.R412.SearchStaticGateTests
import KiwiLean.R412.SearchStaticRulerMeter
/-! Bind the metered rail graph to the actual shape, clue words and physical
recovered tag array. Every numeric value and site checked by the placed
program is reconstructed from that store, even on an invalid decoration. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Stretch.Cone.Run ForestMeter Adaptive Spread
variable {h n:ℕ}
abbrev TagTable (b:Shape h) (n:ℕ) := List (b.Points (X:=Fin n)×(b.Palette×ℕ))
def readTagAt (b:Shape h) (t:TagTable b n) (base:b.Palette) (x:b.Points (X:=Fin n)) :=
  let v:=pegRead (base,0) x t;(v.1.1,v.2+2)
theorem readTagAt_map (b:Shape h) (xs:List (b.Points (X:=Fin n))) (hx:∀x,x∈xs) (base:b.Palette)
    (f:b.Points (X:=Fin n)→b.Palette×ℕ) (x:b.Points (X:=Fin n)) :
    (readTagAt b (xs.map (fun x=>(x,f x))) base x).1=(f x).1 := by
  change (pegRead (base,0) x (xs.map (fun x=>(x,f x)))).1.1=(f x).1
  rw [pegRead_on (base,0) f xs x (hx _)]
def maskBit (b:Shape h) (a:b.Cells) (tb:TagTable b n) (base:b.Palette) (x:b.Points (X:=Fin n)) :=
  let q:=readTagAt b tb base x
  (decide (b.pegTag (b.pieceSources a)=q.1 ∨ b.pegTag (b.pieceTargets a)=q.1),q.2+5)
def pairBit (b:Shape h) (a:b.Cells) (edge:EdgeQ (b.Points (X:=Fin n))) (tb:TagTable b n) (base:b.Palette) (x y:b.Points (X:=Fin n)) :=
  let g:=edge x y;let t:=readTagAt b tb base x;let u:=readTagAt b tb base y
  (g.1 && decide (b.active t.1 a ∧ b.active u.1 a),g.2+t.2+u.2+6)
def assembleAxis (b:Shape h) (a:b.Cells) (edge:EdgeQ (b.Points (X:=Fin n))) (c radius D:ℕ)
    (xs:List (b.Points (X:=Fin n))) (tb:TagTable b n) (base:b.Palette) :=
  let left: b.Points (X:=Fin n):=.inr (b.ruledFrom a);let right:b.Points (X:=Fin n):=.inr (b.ruledTo a)
  let r:=buildRail edge c xs (maskBit b a tb base) radius;let l:=deskDist r.1 left right
  let k:=intervalQ D l.1
  let wire:AxisWire (b.Points (X:=Fin n)) k.1:=⟨left,right,1000000*extent h,railHalf r.1 left right,
    fun j=>railStop edge r.1 xs left right D l.1 j.val,pairBit b a edge tb base⟩
  ((⟨k.1,wire⟩:Σk,AxisWire (b.Points (X:=Fin n)) k),r.2+l.2+k.2+8)
def rowAxis (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (tb:TagTable z.2.key n) (base:z.2.key.Palette) (a:z.2.key.Cells) :=
  let b:=z.2.key;let m:=Fintype.card (b.Points (X:=Fin n));let D:=z.1.val
  assembleAxis b a (hairProbe rows z.2.pegs o) (edgeToll m) (searchRadius h b.level.val D)
    (distanceUnit h b.level.val D) (b.points (List.finRange n)) tb base
#print axioms readTagAt_map
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
