import KiwiLean.R412.SearchStaticAxisViewData
set_option autoImplicit false
set_option maxHeartbeats 45000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Stretch.Cone.Run ForestMeter Adaptive Spread
variable {h n:ℕ}
def siteNumber (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (tb:TagTable z.2.key n) (base:z.2.key.Palette) (a:z.2.key.Cells) (i:ℕ) := z.2.key.siteAt (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) (searchRadius h z.2.key.level.val z.1.val) (distanceUnit h z.2.key.level.val z.1.val) (fun x=>(readTagAt z.2.key tb base x).1) a i
theorem index_read (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (tb:TagTable z.2.key n) (base:z.2.key.Palette) (a:z.2.key.Cells) (j:Fin ((computedView rows o z tb base a).1+1)) : (computedView rows o z tb base a).2.sites j=siteNumber rows o z tb base a j.val := rowAxis_site rows o z tb base a j
#print axioms index_read
theorem index_target (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (tb:TagTable z.2.key n) (base:z.2.key.Palette) (a:z.2.key.Cells) (j:Fin ((incumbentView rows o z tb base a).1+1)) : (incumbentView rows o z tb base a).2.sites j=siteNumber rows o z tb base a j.val := rfl
#print axioms index_target
theorem sites_on_indices {X:Type} {m n:ℕ} (a:Fin (m+1)→X) (b:Fin (n+1)→X) (f:ℕ→X)
    (e:m=n) (L:∀j,a j=f j.val) (R:∀j,b j=f j.val) (j:Fin (m+1)):
    a j=b (j.cast (congrArg (·+1) e)) := by cases e;exact (L j).trans (R j).symm
#print axioms sites_on_indices
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
