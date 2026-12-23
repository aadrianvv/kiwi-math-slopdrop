import KiwiLean.R412.SearchMetadataClockSeeds
import KiwiLean.R412.SearchStaticPriceSeeds
import KiwiLean.R412.SearchStaticScaleEnvelope
/-! Bind the clock constants to the exact binary integer tapes shared with
the LP. All scale inputs (even beyond the last level) return the right
rational with a positive denominator and true finite cost. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 320000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork
def clockScale (bank:List Word) (j:ℕ) := wrapNatural (scaleRead bank j)
theorem clockScale_budget (b:ℕ) : ∃k,∀n,0<n→∀j,let p:=clockScale (scaleBank b n).1 j
    p.1.width+p.2≤(n+2)^k ∧ p.1.valid := by
  obtain ⟨K,H⟩:=scaleLookup_budget b
  let V:=((VisitGrowth.self id).add (VisitGrowth.const 2)).pow K
  obtain ⟨L,Q⟩:=(V.add V).add (VisitGrowth.const 5)
  refine ⟨L,?_⟩;intro n hn j
  let z:=scaleRead (scaleBank b n).1 j
  have P:z.1.length+z.2≤(n+2)^K:=H n hn j
  have C:=wrapNatural_spec z
  change (wrapNatural z).1.width+(wrapNatural z).2≤_ ∧ _
  refine ⟨(show _≤(n+2)^K+(n+2)^K+5 by omega).trans (Q n),C.2.1⟩
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Spread Stretch.Cone.Run BitWork StaticMeter
variable {X:Type} [Fintype X] [DecidableEq X] {h D:ℕ} {b:Shape h} {g:Adj X}
  {xs:List X} {c:b.Clues X} (w:b.PreparedRow g xs c D)
theorem metadataScale (ord:b.WordOrder) (o:X) (j:ℕ) :
    (clockScale (scaleBank (directions h) (count (b:=b) (X:=X))).1 j).1.read=(w.write ord o).scale j :=
  (wrapNatural_spec _).1.trans ((w.numeric_seed_reads ord o).2.2.2 j)
theorem metadataK (ord:b.WordOrder) (o:X) (labelCount:ℕ)
    (C:labelCount=(w.write ord o).labels.length) :
    let a:=baseSeeds h b.level.val (count (b:=b) (X:=X)) D labelCount
    (wrapNatural (a.1.K,1)).1.read=(w.write ord o).K := by
  subst labelCount
  exact (wrapNatural_spec _).1.trans (w.numeric_seed_reads ord o).1
theorem metadataNorm (ord:b.WordOrder) (host:Finset (Route b.RawRays)) (o:X) (m:ℕ)
    (J:RawMatrix.Columns (b.Points (X:=X)) w.Label (b.rowSteps g c D w.tag) (levelCount (b:=b) (X:=X))↪Fin m)
    (e:b.Cells):
    (naturalWire (1000000*extent h)).1.read=(w.rawTables ord host o J).norm e := by
  simp only [(naturalWire_spec _).1,Nat.cast_mul,Nat.cast_ofNat];rfl
theorem metadataB (ord:b.WordOrder) (host:Finset (Route b.RawRays)) (o:X) (m:ℕ)
    (J:RawMatrix.Columns (b.Points (X:=X)) w.Label (b.rowSteps g c D w.tag) (levelCount (b:=b) (X:=X))↪Fin m):
    (naturalWire (directions h)).1.read=((w.rawTables ord host o J).b:ℚ) := (naturalWire_spec _).1
#print axioms metadataK
#print axioms metadataScale
#print axioms metadataNorm
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
