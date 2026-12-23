import KiwiLean.R412.SearchStaticTollAlgebra
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
def widthQuote (c d o s v:ℕ) := 4+(c+3)+o+(1+c*(d+4))+s+v+4
theorem widthQuote_grows {A:Type} {r c d o s v:A→ℕ} (C:VisitGrowth r c) (D:VisitGrowth r d)
    (O:VisitGrowth r o) (S:VisitGrowth r s) (V:VisitGrowth r v) :
    VisitGrowth r (fun a=>widthQuote (c a) (d a) (o a) (s a) (v a)) := by
  let cc:Growing r:=⟨c,C⟩;let dd:Growing r:=⟨d,D⟩;let oo:Growing r:=⟨o,O⟩;let ss:Growing r:=⟨s,S⟩;let vv:Growing r:=⟨v,V⟩
  exact (4+(cc+3)+oo+(1+cc*(dd+4))+ss+vv+4).bound
structure WidthParts (c d o K den l fee v:ℕ) : Prop where
  base:4≤widthQuote c d o (K+den+l+fee) v
  cols:c+3≤widthQuote c d o (K+den+l+fee) v
  obs:o≤widthQuote c d o (K+den+l+fee) v
  addr:1+c*(d+4)≤widthQuote c d o (K+den+l+fee) v
  Ksize:K≤widthQuote c d o (K+den+l+fee) v
  denSize:den≤widthQuote c d o (K+den+l+fee) v
  lenSize:l≤widthQuote c d o (K+den+l+fee) v
  scale:v≤widthQuote c d o (K+den+l+fee) v
theorem widthParts (c d o K den l fee v:ℕ) : WidthParts c d o K den l fee v := by
  constructor <;> unfold widthQuote <;> omega
#print axioms widthQuote_grows
#print axioms widthParts
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
