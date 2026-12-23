import KiwiLean.R412.SearchMetadataAxisBuild
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 95000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Spread Stretch.Cone.Run ForestMeter
attribute [local irreducible] rowAxis Shape.rowSteps Shape.ruledAt Shape.siteAt buildAxisRows
variable {h n:ℕ}
theorem actual_site_at_rank (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (t:TagTable z.2.key n)
    (base:z.2.key.Palette) (k:ℕ) (e:z.2.key.Cells) (j:Fin ((rowAxis rows o z t base e).1.1+1)):
    (savedSite (buildAxisRows rows o z t base k).1 (.inl o) k e j.val).1=
      z.2.key.siteAt (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) (searchRadius h z.2.key.level.val z.1.val)
        (distanceUnit h z.2.key.level.val z.1.val) (fun x=>(readTagAt z.2.key t base x).1) e j.val:=by
  let A:=rowAxis rows o z t base e;let xs:=z.2.key.points (List.finRange n)
  have f:=axisFromRows_eq rows o z t base k k e
  have P:=congrArg (fun u:FrozenAxis (z.2.key.Points (X:=Fin n))=>(u.siteRead (.inl o) k j.val).1) f
  have Q:=frozenSite_actual A.1.2 xs k k (.inl o) j
  exact P.trans (Q.trans (rowAxis_site rows o z t base e j))
#print axioms actual_site_at_rank
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
