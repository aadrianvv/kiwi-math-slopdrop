import KiwiLean.R412.SearchTapeFeeQueryTransfer
import KiwiLean.R412.SearchTapeFieldReadCost
import KiwiLean.R412.SearchTapeGraphSetupCost
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter Adaptive PrivateGrid Stretch.Cone.Run
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
attribute [local irreducible] bareCode PageMeta.tryPositive PageMeta.storedSubmit readSupplyRegisters
theorem fees_of_page_bills (h J:ℕ)(paid:PresentPageBill H h J):
    ∃k:ℕ,∀(n:ℕ)(bits:Word)(L:SourceLaws n bits)(len:bits.length=n^2)(hn:2≤n)(con:(sourceGraph n bits L).Connected),
      let pages:=(bareCode H h n bits L len hn con).1
      ∀(i:Fin pages.length)(b:CoinField (deckWidth pages i).1),
        (fieldRun (deckWidth pages) (deckRun pages (physicalSubmit bits)) i b).2≤(n+2)^k:=by
  let src:=PriceCase.srcSize h (fixedNamePower h)
  let f:=fun a:PriceCase h (fixedNamePower h)=>(a.n+2)^J
  have jf:PriceCase.Grow f:=((Growth.self src).add (Growth.const 2)).pow J
  obtain ⟨c,pc⟩:=PriceCase.growPositiveCap f jf
  obtain ⟨d,nd⟩:=initial_uniform H h
  let v:=Growing.source (id:ℕ→ℕ);let t:Growing (id:ℕ→ℕ):=(v+2)^d
  let op:Growing (id:ℕ→ℕ):=3+t*(2*t+4)+(v+2)^c+6
  obtain ⟨k,K⟩:=op.bound
  refine ⟨k,?_⟩
  intro n bits L len hn con pages i b
  have size:pages.length≤t.read n:=(nd n bits L len hn con).2.1
  have refs:refBill pages.length≤3+t.read n*(2*t.read n+4):=by unfold refBill;gcongr
  have x:=deckRun_toll pages (physicalSubmit bits) i (List.ofFn b)
  change (deckRun pages (physicalSubmit bits) i (List.ofFn b)).2≤_
  apply le_trans x;apply le_trans _ (K n)
  have B:(printedRun (physicalSubmit bits) pages[i] (List.ofFn b)).2≤(n+2)^c+3:=by
    apply read_fee_at
    intro imageV rows Q v
    have P:=bareCode_payload_contract (h:=h) H (feeQuery c H)
      (fun a s host _=>feeQuery_at_case J c paid pc a s host)
      n bits L len hn con pages[i] (List.getElem_mem ..) (imageV,rows) Q
    exact P bits len (tapeCells_eq n bits).symm v
  change _≤3+t.read n*(2*t.read n+4)+(n+2)^c+6;omega
#print axioms fees_of_page_bills
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
