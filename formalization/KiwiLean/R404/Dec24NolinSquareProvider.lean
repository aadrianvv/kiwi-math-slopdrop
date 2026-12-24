import KiwiLean.R404.Dec24NolinFourOrigin
import KiwiLean.R404.Dec24NolinStripSource
/-! The characteristic-length supplier uses Nolin's literal alternating
punctured-origin word at the exact square radius. It does not assume
a critical rhombus asymptotic or identify its limiting constant with
the Euclidean one. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set MeasureTheory Clock RectPivotal
theorem PublishedStrips.of_square_word {ε q g η:ℝ}(freeEnds:Bool)
    (ep:0<ε)(eh:ε<1/2)(qp:0<q)(gp:0<g)(hp:0<η)
    (crossing:∀ p:Bias,∀ color:Bool,∀ n:ℕ,3≤n→embeddedWindow p (nolinLength ε) n →
     q≤(siteLaw (if color then p else unitInterval.symm p)).real (relaxedHorizontal (-1) (-1) (803*n) n))
    (product:∀ p:Bias, (p:ℝ)≠1/2 → |(p:ℝ)-1/2|<η →
     g≤|(p:ℝ)-1/2| * (nolinLength ε p:ℝ)^2*
       (siteLaw KiwiLean.R398.Arm.critical).real (fourOriginWord freeEnds (nolinLength ε p))) :
    PublishedStrips ε q g η :=
  ⟨ep,eh,qp,gp,hp,crossing,fun p n b=>product_word_to_envelope freeEnds (product p n b)⟩
#print axioms PublishedStrips.of_square_word
end KiwiLean.R404.Triangular.OrdinaryArms
