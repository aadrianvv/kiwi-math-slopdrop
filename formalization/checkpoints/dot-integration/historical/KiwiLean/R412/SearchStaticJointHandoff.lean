import KiwiLean.R412.SearchStaticRawPort
import KiwiLean.R412.SearchStaticSourceProvenance
import KiwiLean.R412.SearchStaticPricedQuality
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter BitWork SparseMeter
attribute [local irreducible] fixedNamePower acceptedLP physicalGate Shape.prepareRow
set_option backward.isDefEq.respectTransparency true
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
theorem bareCode_word_contract (h:ℕ):∃k,∀(H:Diagram V E)(n:ℕ)(bits:List Bool)(L:SourceLaws n bits)
    (len:bits.length=n^2)(hn:2≤n)(con:(sourceGraph n bits L).Connected),
    ∀p∈(bareCode H h n bits L len hn con).1,∀imageV out,p.2=some (imageV,out)→
        out.length≤(n+2)^k ∧ ∀t∈out,t.cells.length≤(n+2)^k ∧ t.Fits ((n+2)^k) ∧ positiveLine t := by
  obtain ⟨k,K⟩:=PriceCase.stored_word_budget h (fixedNamePower h)
  refine ⟨k,?_⟩;intro H n bits L len hn con p hp imageV out hv
  let Q:RawPredicate h:=fun m _ _ _ _ lines=>lines.length≤(m+2)^k ∧
    ∀t∈lines,t.cells.length≤(m+2)^k ∧ t.Fits ((m+2)^k) ∧ positiveLine t
  exact bareRaw_projection (h:=h) H Q (fun a _ _ _=>K a) n bits L len hn con p hp (imageV,out) hv
#print axioms bareCode_word_contract
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
