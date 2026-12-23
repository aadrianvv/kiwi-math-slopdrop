import KiwiLean.R412.SearchStaticGateTests
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Stretch.Cone.Run ForestMeter Adaptive Spread
variable {h n:ℕ}
theorem valid_copy {X:Type} {n k D:ℕ} (a:RulerRow X n D) (b:RulerRow X k D) (e:n=k)
    (l:a.left=b.left) (r:a.right=b.right) (norm:a.norm=b.norm) (rad:∀x,a.radial x=b.radial x)
    (site:∀j,a.sites j=b.sites (j.cast (congrArg (·+1) e))) (pair:∀x y,a.pair x y=b.pair x y) :
    a.Valid↔b.Valid := by
  cases e
  have sites:a.sites=b.sites:=funext site
  have rs:a.radial=b.radial:=funext rad
  have pp:a.pair=b.pair:=funext (fun x=>funext (pair x))
  simp only [RulerRow.Valid,l,r,norm,rs,sites,pp]
#print axioms valid_copy
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
