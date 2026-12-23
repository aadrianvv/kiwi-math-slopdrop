import KiwiLean.R412.SearchStaticGrowthCircuit
/-! Closure of concrete (addition, multiplication and fixed-exponent)
meter circuits. The reduction never treats an input-dependent exponent
as a polynomial and never packages an unverified monotonicity premise. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
syntax "meter_poly" : tactic
macro_rules
  | `(tactic|meter_poly) => `(tactic|first
      | assumption
      | exact VisitGrowth.self _
      | exact VisitGrowth.const _
      | (apply VisitGrowth.add <;> meter_poly)
      | (apply VisitGrowth.mul <;> meter_poly)
      | (apply VisitGrowth.pow <;> meter_poly))
variable {A:Type} {s:A→ℕ}
theorem fixed_word_polynomial (a b:A→ℕ) (u v:ℕ) (h:VisitGrowth s a) (j:VisitGrowth s b) :
    VisitGrowth s (fun x=>(3*(a x+16)^u+1)*(v*b x+5)+2) := by meter_poly
theorem compose (a:A→ℕ) (f:ℕ→ℕ) (ha:VisitGrowth s a) (hf:VisitGrowth id f) :
    VisitGrowth s (fun x=>f (a x)) := ha.trans (hf.pull a)
#print axioms fixed_word_polynomial
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
