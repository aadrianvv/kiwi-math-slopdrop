import KiwiLean.R412.SearchTapeFeePortals
import KiwiLean.R412.SearchTapeReportStore
import KiwiLean.R412.SearchTapeSignalBankCost
/-! Change a bound on a stored report by numerical dimensions only;
the report bytes, edge labels, geometry and score functions stay fixed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open BitWork ReportPrice
variable {h k:ℕ} (a:PriceCase h k) {X E:Type}
def WireLimits (cartX devX edgeCount names N M l s:ℕ) (out:ReportStore X E×ℕ)
    (ex:X→X→Bool×ℕ) (ee:E→E→Bool×ℕ):Prop :=
  let old:=a.oldBox cartX names N M s
  let joint:=a.terminalJoint N M s old
  let score:=ReportPrice.score N M a.railBox a.scalarBox a.scalarBox (a.probeBox M s) a.rightCash
  let amp:=ReportPrice.amp a.scalarBox l M
  let lg:=ReportPrice.long a.scalarBox ⟨amp.width,2⟩ ⟨(ReportPrice.peakRead edgeCount a.addressCash score.width).width,2⟩
    (ReportPrice.lip l M) devX
  out.2≤postBill devX edgeCount N M l joint a.railBox a.scalarBox a.scalarBox (a.probeBox M s) a.scalarBox a.rightCash a.addressCash ∧
  (∀x y,(⟨joint.width+1,oldLookup devX a.addressCash⟩:QueryCap).Holds (out.1.distance ex x y)) ∧
  ReportPrice.SignalCaps out.1.signal ee ex score ⟨amp.width,2*amp.width+3⟩ ⟨lg.width,2*lg.width+3⟩
    (ReportPrice.bankScoreFee edgeCount devX a.addressCash) (ReportPrice.bankLengthFee edgeCount a.addressCash)
theorem wireMove {c d e n N M l s c' d' e' n' N' M' l' s':ℕ}
    (out:ReportStore X E×ℕ) (ex:X→X→Bool×ℕ) (ee:E→E→Bool×ℕ)
    (hc:c=c') (hd:d=d') (he:e=e') (hn:n=n') (hN:N=N') (hM:M=M') (hl:l=l') (hs:s=s')
    (raw:a.WireLimits c d e n N M l s out ex ee):a.WireLimits c' d' e' n' N' M' l' s' out ex ee:=by
  subst c';subst d';subst e';subst n';subst N';subst M';subst l';subst s';exact raw
#print axioms wireMove
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
