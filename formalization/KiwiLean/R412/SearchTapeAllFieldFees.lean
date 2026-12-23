import KiwiLean.R412.SearchTapePriceCaseBudget
import KiwiLean.R412.SearchTapeBareFields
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
def AllSendFees (H:Diagram V E) (h J:ℕ):Prop :=
  ∀(a:PriceCase h (fixedNamePower h))(p:Placement H a.z.2.key)(s:a.z.2.key.Script)
    [Nonempty a.z.2.key.Cells](placed:placementBook H a.z.2.key=some p)(bits:Word),
    bits.length=a.n^2→flatAdj bits=edgeVal (rowEdge a.rows)→
    ∀b,a.KeptSendFee p s placed bits b ((a.n+2)^J)
theorem all_field_fees (h J:ℕ)(paid:AllSendFees H h J):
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
  let cond:=fun (r:ℕ)(rows:Cells r)(_o:Fin r)(g:SerialCell h (Fin r))(s:g.2.key.Script)
    (out:PageMeta H g s×List RawLine)=>∀(bits:Word),bits.length=r^2→flatAdj bits=edgeVal (rowEdge rows)→
      ∀b:CoinField out.1.regs.fairBits,(out.1.tryPositive out.2 (List.ofFn b) (out.1.storedSubmit bits)).2≤(r+2)^c
  have pass:∀(a:PriceCase h (fixedNamePower h))(s:a.z.2.key.Script)(host:HostPass H a.z.2.key),
      a.z.2.key.prepareRow (edgeVal (rowEdge a.rows)) (List.finRange a.n) (clues a.o a.z.2) a.z.1.val=some a.w→
      cond a.n a.rows a.o a.z s ((a.put H s host a.d rfl).1,a.charge.1):=by
    intro a s host _prepared
    let inst:=host.2
    letI : Nonempty a.z.2.key.Cells:=inst
    obtain ⟨p,hp⟩:=host.1
    unfold cond;rw [a.put_page_eq H s host a.d rfl p hp]
    intro words nw graph u
    let e:=alignCoins (a.expectedRegisters p s hp).words
    have q:=a.positive_budget p s hp words (e u) (f a) (paid a p s hp words nw graph (e u))
    simpa only [e,alignBits] using q.trans (pc a)
  have size:pages.length≤t.read n:=(nd n bits L len hn con).2.1
  have refs:refBill pages.length≤3+t.read n*(2*t.read n+4):=by unfold refBill;gcongr
  have x:=deckRun_toll pages (physicalSubmit bits) i (List.ofFn b)
  change (deckRun pages (physicalSubmit bits) i (List.ofFn b)).2≤_
  apply le_trans x;apply le_trans _ (K n)
  have B:(printedRun (physicalSubmit bits) pages[i] (List.ofFn b)).2≤(n+2)^c+3:=by
    rcases Q:pages[i].2 with _|⟨m,raw⟩
    · simp only [printedRun,Q];omega
    let v:=alignCoins (positive_width pages i m raw Q) b
    have B:=bareCode_payload_contract H cond pass n bits L len hn con pages[i] (List.getElem_mem ..) (m,raw) Q
      bits len (tapeCells_eq n bits).symm v
    simpa only [printedRun,physicalSubmit,Q,v,alignBits] using Nat.add_le_add_right B 3
  change _≤3+t.read n*(2*t.read n+4)+(n+2)^c+6;omega
#print axioms all_field_fees
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
