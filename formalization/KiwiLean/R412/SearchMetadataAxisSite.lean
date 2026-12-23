import KiwiLean.R412.SearchMetadataAxisSample
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 95000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Spread Stretch.Cone.Run ForestMeter
attribute [local irreducible] rowAxis Shape.rowSteps Shape.ruledAt Shape.siteAt buildAxisRows
variable {h n:ℕ}
theorem savedSite_exact (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (t:TagTable z.2.key n)
    (base:z.2.key.Palette) (w:z.2.key.PreparedRow (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val)
    (T:∀x,(readTagAt z.2.key t base x).1=w.tag x) (k:ℕ) (i:w.Pins) :
    (savedSite (buildAxisRows rows o z t base k).1 (.inl o) k i.1 i.2.val).1=w.rowMark i := by
  let e:=i.1;let u:=i.2.val
  have R: (rowAxis rows o z t base e).1.1=z.2.key.rowSteps (edgeVal (rowEdge rows)) (clues o z.2) z.1.val w.tag e:=
    (rowAxis_count rows o z t base e).trans (congrArg (fun colours=>
      z.2.key.rowSteps (edgeVal (rowEdge rows)) (clues o z.2) z.1.val colours e) (funext T))
  have U:u<(rowAxis rows o z t base e).1.1+1:=by rw [R];exact i.2.isLt
  have J:=actual_site_at_rank rows o z t base k e ⟨u,U⟩
  have Q:=congrArg (fun colours=>z.2.key.siteAt (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2)
    (searchRadius h z.2.key.level.val z.1.val) (distanceUnit h z.2.key.level.val z.1.val) colours e u) (funext T)
  exact J.trans Q
#print axioms savedSite_exact
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
