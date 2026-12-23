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
private theorem axisFromRows_whole {X E:Type} [DecidableEq E] (f:E→FrozenAxis X×ℕ)
    (ids:List E) (u:ℕ) (e:E) (H:e∈ids): (axisFromRows (wholeList f ids).1 u e).1=(f e).1:=by
  change (pegRead (⟨[],[]⟩:FrozenAxis X) e (wholeList f ids).1).1=_
  rw [wholeList_val]
  exact pegRead_on _ (fun j=>(f j).1) ids e H
theorem axisFromRows_eq (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (t:TagTable z.2.key n)
    (base:z.2.key.Palette) (k u:ℕ) (e:z.2.key.Cells) :
    (axisFromRows (buildAxisRows rows o z t base k).1 u e).1=
      (freezeAxis (rowAxis rows o z t base e).1.2 (z.2.key.points (List.finRange n)) k).1 := by
  let b:=z.2.key;let xs:=b.points (List.finRange n)
  let f:=fun j:b.Cells=>let a:=rowAxis rows o z t base j;let v:=freezeAxis a.1.2 xs k;(v.1,a.2+v.2+4)
  exact axisFromRows_whole f b.standardWords.edges u e (b.standardWords_covers e)
def savedRad {X E:Type} [DecidableEq E] [DecidableEq X] (as:List (E×FrozenAxis X)) (k:ℕ) (e:E) (x:X) :=
  let q:=axisFromRows as k e;let y:=q.1.radialRead k x
  (y.1,q.2+y.2+3)
def savedSite {X E:Type} [DecidableEq E] (as:List (E×FrozenAxis X)) (o:X) (k:ℕ) (e:E) (j:ℕ) :=
  let q:=axisFromRows as k e;let y:=q.1.siteRead o k j
  (y.1,q.2+y.2+3)
#print axioms axisFromRows_eq
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end
