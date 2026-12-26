import KiwiLean.R404.Dec26TrueUniformMeshEdits
import KiwiLean.R404.Dec26TrueParentPortPrice
import KiwiLean.R404.Dec26AdaptiveSiteSandwich
/-! Quantitative same-sample stability for *all* arbitrary fillings
between two prescribed physical inner/outer test triples. With fixed
terminal sandwiches this includes field-dependent choices of the room,
not just a separately-priced deterministic staircase. A bank lying on an
excluded source wall may not be left out of the lower sandwich. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory Filter GPSPlane.Cutoff.Moment.Seam
open KiwiLean.R398.Arm (critical)
open scoped Classical Topology
noncomputable section

structure PerturbedTest (D P Q:Rect)(n e:ℕ) where
  room:Rect
  source:Rect
  target:Rect
  boardClose:nearEdges room (Frame.scaleRect D n) e
  srcClose:nearEdges source (Frame.scaleRect P n) e
  dstClose:nearEdges target (Frame.scaleRect Q n) e
  roomSrc:source.inside room
  roomDst:target.inside room
  srcValid:validRect source
  dstValid:validRect target

theorem actual_adaptive_room_and_banks {D P Q:Rect}(dx:D.xlo<D.xhi)(dy:D.ylo<D.yhi)
    (vp:validRect P)(vq:validRect Q)(pin:P.inside D)(qin:Q.inside D)(dis:Disjoint P.sites Q.sites)
    {K C ξ:ℝ}(kp:0≤K)(cp:0≤C)(xp:0<ξ)
    (four:∀c:Site,∀n t:ℕ,2≤n→2≤t→(siteLaw critical).real (gateLoss c n (n*t^8-1))≤K*regularRatio n t^(5/4:ℝ))
    (one:∀c:Site,∀n t:ℕ,2≤n→2≤t→(siteLaw critical).real (cornerLoss c (n+(n*t^8-1+2)) (n*t^9))≤C*cornerRatio n t^ξ)
    (micro:∀w:ℕ,∀δ:ℝ,0<δ→∃q:ℕ,0<q ∧ ∀ᶠ n:ℕ in atTop,∀e:ℕ,e*q≤n→
        boundedPortFee (siteLaw critical) (n*w) n e δ)
    {ε:ℝ}(ep:0<ε):
    ∃L:ℕ,0<L ∧ ∀n e:ℕ,(e+1)*L≤n→∀l h:PerturbedTest D P Q n e,∀b:Bool,
     (siteLaw critical).real (entireAdaptiveMismatch (Frame.scaleRect D n) (Frame.scaleRect P n) (Frame.scaleRect Q n)
         l.room l.source l.target h.room h.source h.target b)<ε:=by
  have third:0<ε/3:=by positivity
  have parent:=original_parent_from_port_price vp vq pin qin dis micro
  obtain ⟨L,lp,cost⟩:=uniform_every_mesh_edit dx dy vp vq pin qin dis
     (fun _ dp=>aligned_small_relative_room_edit dx dy vp vq pin qin dis kp cp xp four one parent micro dp)
     micro third
  refine ⟨L,lp,?_⟩
  intro n e thin l h b
  have price (t:PerturbedTest D P Q n e):=
    cost n e thin t.room t.source t.target t.boardClose t.srcClose t.dstClose t.roomSrc t.roomDst t.srcValid t.dstValid b
  exact (all_domain_fills_price (siteLaw critical) _ _ _ l.room l.source l.target h.room h.source h.target b).trans_lt
    (by linarith only [price l,price h,ep])

#print axioms actual_adaptive_room_and_banks
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams

