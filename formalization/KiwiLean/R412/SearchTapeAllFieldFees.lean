import KiwiLean.R412.SearchTapePriceCaseBudget
import KiwiLean.R412.SearchTapeSendContract
import KiwiLean.R412.SearchTapeFieldBillAssembly
import KiwiLean.R412.SearchTapeGraphSetupCost
import KiwiLean.R412.SearchStaticSourceProvenance
/-! Pull back the physical positive-page cost through the actual emitted
input list, preserving absent candidates and per-index lookup overhead. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter Adaptive PrivateGrid
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
theorem all_field_fees (h J:ℕ)(paid:AllSendFees H h J):
    ∃k:ℕ,∀(n:ℕ)(bits:Word)(L:SourceLaws n bits)(len:bits.length=n^2)(hn:2≤n)(con:(sourceGraph n bits L).Connected),
      let pages:=(bareCode H h n bits L len hn con).1
      ∀(i:Fin pages.length)(b:CoinField (deckWidth pages i).1),
        (fieldRun (deckWidth pages) (deckRun pages (physicalSubmit bits)) i b).2≤(n+2)^k:=by
  apply fees_of_page_bills h J
  intro a p s _ hp words len graph b
  exact a.positive_budget p s hp words b ((a.n+2)^J) (paid a p s hp words len graph b)
#print axioms all_field_fees
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
