import KiwiLean.R412.SearchMetadataRawRight

/-! A physical rail contract. Group the five field laws before
specializing the dependent register types to a large emitted Code.
The right register is still exactly the last site of the true tables. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Bump.Exact
variable {X I L E:Type} [DecidableEq X] [DecidableEq E] {N m:ℕ} {n:E→ℕ}
  (T:Tables X I L E N m n) (raw:E→X→ℚ) (as:List (E×FrozenAxis X)) (o:X) (k:ℕ) (left:E→X)
def RailFields (e:E) (x:X) (j:Fin (n e+1)):Prop:=
  (savedFraction as k e x).1.read=raw e x ∧ (savedCount as k e).1=n e ∧
  (savedSite as o k e j.val).1=T.site e j ∧ (savedRight as o k e).1=T.right e ∧ left e=T.left e
theorem RailFields.assemble
    (r:∀e x,(savedFraction as k e x).1.read=raw e x)
    (c:∀e,(savedCount as k e).1=n e)
    (s:∀e (i:Fin (n e+1)),(savedSite as o k e i.val).1=T.site e i) (l:∀e,left e=T.left e)
    (e:E) (x:X) (j:Fin (n e+1)):RailFields T raw as o k left e x j:=
  ⟨r e x,c e,s e j,rightFromSites T as o k c s e,l e⟩
#print axioms RailFields.assemble
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
