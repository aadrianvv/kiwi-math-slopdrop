import KiwiLean.R412.SearchMetadataAxisBuild
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 95000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Spread Stretch.Cone.Run ForestMeter
variable {h n:ℕ}
theorem savedRad_exact (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (t:TagTable z.2.key n)
    (base:z.2.key.Palette) (w:z.2.key.PreparedRow (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val)
    (T:∀x,(readTagAt z.2.key t base x).1=w.tag x) (k:ℕ) (e:z.2.key.Cells) (x:z.2.key.Points (X:=Fin n)):
    (savedRad (buildAxisRows rows o z t base k).1 k e x).1.read=w.feed e x := by
  let b:=z.2.key;let X:=b.Points (X:=Fin n);let xs:=b.points (List.finRange n)
  let a:=rowAxis rows o z t base e
  have P:=axisFromRows_eq rows o z t base k k e
  have F:=congrArg (fun u:FrozenAxis X=>(u.radialRead k x).1) P
  have L:=frozenRad_actual a.1.2 xs (b.points_complete List.mem_finRange) k k x
  change _=b.ruledAt (edgeVal (rowEdge rows)) (clues o z.2) (searchRadius h b.level.val z.1.val) w.tag e x
  exact (congrArg Half.read (F.trans L)).trans ((rowAxis_radial rows o z t base e x).trans
    (congrArg (fun colours=>b.ruledAt (edgeVal (rowEdge rows)) (clues o z.2)
      (searchRadius h b.level.val z.1.val) colours e x) (funext T)))
#print axioms savedRad_exact
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
