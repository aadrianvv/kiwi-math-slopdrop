import KiwiLean.R412.SearchMetadataRailHeads
import KiwiLean.R412.RationalRadius

/-! The terminal site's index is the actual saved degree. This
transfer works for arbitrary site tapes, not merely successful
drawings, and keeps the dependent last index abstract. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Bump.Exact
variable {X I L E:Type} [DecidableEq E] {N m:ℕ} {n:E→ℕ}
theorem rightFromSites (T:Tables X I L E N m n) (as:List (E×FrozenAxis X)) (o:X) (k:ℕ)
    (count:∀e,(savedCount as k e).1=n e)
    (sites:∀e (i:Fin (n e+1)),(savedSite as o k e i.val).1=T.site e i) (e:E):
    (savedRight as o k e).1=T.right e:=by
  change (savedSite as o k e (savedCount as k e).1).1=_
  rw [count e]
  exact sites e (Fin.last (n e))
#print axioms rightFromSites
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
