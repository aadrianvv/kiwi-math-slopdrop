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
  change (((axisFromRows (buildAxisRows rows o z t base k).1 k e).1.radialRead k x).1).read=_
  rw [axisFromRows_eq,frozenRad_actual _ _ (z.2.key.points_complete List.mem_finRange)]
  exact (rowAxis_radial rows o z t base e x).trans (congrArg (fun colours=>
    z.2.key.ruledAt (edgeVal (rowEdge rows)) (clues o z.2) (searchRadius h z.2.key.level.val z.1.val) colours e x) (funext T))
theorem savedSite_exact (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (t:TagTable z.2.key n)
    (base:z.2.key.Palette) (w:z.2.key.PreparedRow (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val)
    (T:∀x,(readTagAt z.2.key t base x).1=w.tag x) (k:ℕ) (i:w.Pins) :
    (savedSite (buildAxisRows rows o z t base k).1 (.inl o) k i.1 i.2.val).1=w.rowMark i := by
  let a:=rowAxis rows o z t base i.1
  have E:a.1.1=z.2.key.rowSteps (edgeVal (rowEdge rows)) (clues o z.2) z.1.val w.tag i.1:=
    (rowAxis_count rows o z t base i.1).trans (by rw [funext T])
  let j:Fin (a.1.1+1):=i.2.cast (congrArg (·+1) E.symm)
  change ((axisFromRows (buildAxisRows rows o z t base k).1 k i.1).1.siteRead (.inl o) k j.val).1=_
  rw [axisFromRows_eq]
  change ((freezeAxis a.1.2 _ k).1.siteRead (.inl o) k j.val).1=_
  refine (frozenSite_actual a.1.2 (z.2.key.points (List.finRange n)) k k (.inl o) j).trans ?_
  exact (rowAxis_site rows o z t base i.1 j).trans (congrArg (fun colours=>
    z.2.key.siteAt (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) (searchRadius h z.2.key.level.val z.1.val)
      (distanceUnit h z.2.key.level.val z.1.val) colours i.1 i.2.val) (funext T))
#print axioms savedRad_exact
#print axioms savedSite_exact
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end
