import KiwiLean.R412.SearchStaticTollAlgebra
/-! Size the dense copier and compose two already measured registers over abstract values, before specializing to a large physical database. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
def copyQuote (e d c g:ℕ) := (1+e*(d+d+d+4+4)+e+3)+d+d+c+g*((3*e+1)*(d+2)+d+4)+8
theorem copyQuote_grows {A:Type} {r e d c g:A→ℕ} (E:VisitGrowth r e) (D:VisitGrowth r d) (C:VisitGrowth r c) (G:VisitGrowth r g) :
    VisitGrowth r (fun a=>copyQuote (e a) (d a) (c a) (g a)) := by
  let ee:Growing r:=⟨e,E⟩;let dd:Growing r:=⟨d,D⟩;let cc:Growing r:=⟨c,C⟩;let gg:Growing r:=⟨g,G⟩
  exact ((1+ee*(dd+dd+dd+4+4)+ee+3)+dd+dd+cc+gg*((3*ee+1)*(dd+2)+dd+4)+8).bound
theorem payBoth {A:Type} (gg tt width:ℕ) (u v:A×ℕ) (out:Option A×ℕ)
    (had:out=(some u.1,gg+tt+u.2+8)) (paid:u=(v.1,width+v.2+3)) :
    out=(some v.1,gg+tt+(width+v.2+3)+8) := by rw [had,paid]
#print axioms copyQuote_grows
#print axioms payBoth
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
