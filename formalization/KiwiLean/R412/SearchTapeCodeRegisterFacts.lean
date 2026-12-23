import KiwiLean.R412.SearchStaticSweepScan
/-! Read back all actual unary and binary sweep registers as a block before specializing to a large physical page. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive
variable {X V E:Type} {H:Diagram V E}
theorem codeRegisterFacts (C:Code X H) (a:SweepSource) (h:a=formalSweep C):
    a.levels=C.N ∧ a.paint=C.l ∧ a.window=C.w ∧ a.bitHeader=C.bits ∧
    (a.reg .M).1=4096*C.j ∧ (a.reg .A).1=cutBound C.N (Fintype.card C.X) ∧
    (a.reg .R).1=outer C.m (cutBound C.N (Fintype.card C.X)) ∧ (a.reg .T).1=C.steps ∧ (a.reg .t).1=2*(C.l+4):=by
  subst a
  exact ⟨rfl,rfl,rfl,rfl,(formalSweep C).reg_val .M,(formalSweep C).reg_val .A,
    (formalSweep C).reg_val .R,(formalSweep C).reg_val .T,(formalSweep C).reg_val .t⟩
#print axioms codeRegisterFacts
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
