import KiwiLean.R412.SearchStaticWidthMeter
/-! Genuine dependent double lookup. The proofs fixing the two present
entries are erased; different equalities cannot change the paid output. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
universe u v w
variable {A:Type u} {B:Type v} {C:Type w} {r:Option A} {t:Option B}
def dispatchPair (r:Option A) (t:Option B) (no:C) (yes:(a : A) → (b : B) → (r = some a) → (t = some b) → C) : C :=
  match r,t with
  | some a,some b=>yes a b rfl rfl
  | _,_=>no
theorem dispatchPair_hit {a:A} {b:B} (hr:r=some a) (ht:t=some b)
    (no:C) (yes:(a : A) → (b : B) → (r = some a) → (t = some b) → C) : dispatchPair r t no yes=yes a b hr ht := by
  subst r;subst t;rfl
theorem absent_of_false {X:Type u} (x:Option X) (e:x.isSome=false) : x=none := by
  cases x <;> simp_all
#print axioms dispatchPair_hit
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
