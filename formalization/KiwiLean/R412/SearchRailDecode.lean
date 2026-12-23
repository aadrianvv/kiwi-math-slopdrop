import KiwiLean.R412.SearchRulerCast

/-! Rail decoding with a fixed, explicitly named dependent transport.
The equality recursor is checked with abstract natural indices, not a
large graph-dependent concrete expression substituted for either index. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.RulerRow
open Adaptive
variable {X : Type} [Fintype X] [DecidableEq X] {n m D : ℕ}
theorem decode_named (a : RulerRow X n D) (b : Ruler X m D) (hn : n=m)
    (hl : a.left=b.left) (hr : a.right=b.right) (hρ : ∀ x,(a.radial x:ℝ)=b.ρ x)
    (hs : ∀ i,a.sites i=b.site (i.cast (congrArg (·+1) hn)))
    (hp : ∀ x y, a.pair x y=true ↔ b.paired.Adj x y)
    (ht : ∀ x y, a.tie x y=true ↔ b.tied x y) (hnorm : (a.norm:ℝ)=b.norm) :
    a.decode = some (Ruler.fromIndex hn b) := by
  cases hn
  exact Reads.decode ⟨hl,hr,hρ,funext hs,hp,ht,hnorm⟩
#print axioms decode_named
end KiwiLean.R412.Routing.Diagram.Search.RulerRow
