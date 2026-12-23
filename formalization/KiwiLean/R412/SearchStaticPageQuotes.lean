import KiwiLean.R412.SearchStaticRegisterQuotes
import KiwiLean.R412.SearchStaticSweepPage
import KiwiLean.R412.SearchStaticSweepSize
import KiwiLean.R412.SearchStaticImagePort
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open ForestMeter BitWork Adaptive
variable {h n k:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
attribute [local irreducible] fixedNamePower PriceCase.put readSupplyRegisters readGateRegisters sourceScan SweepSource.reg
theorem PriceCase.gateCostAt (a:PriceCase h k) (s:a.z.2.key.Script) (u:HostPass H a.z.2.key) :
    (readGateRegisters (a.put H s u a.d rfl).1).2=gateQuote a.sweepSource:=by
  obtain ⟨pl,placed⟩:=u.1
  let : Nonempty a.z.2.key.Cells:=u.2
  exact (gateQuote_read (a.put H s u a.d rfl).1).trans (congrArg gateQuote (a.put_sweep_source s u a.d rfl pl placed))
theorem PriceCase.coinCostAt (a:PriceCase h k) (s:a.z.2.key.Script) (u:HostPass H a.z.2.key) :
    let p:=(a.put H s u a.d rfl).1
    (readSupplyRegisters p).2+(readSupplyRegisters p).1.2.fairBits=coinQuote a.sweepSource:=by
  obtain ⟨pl,placed⟩:=u.1
  let : Nonempty a.z.2.key.Cells:=u.2
  exact (coinQuote_read (a.put H s u a.d rfl).1).trans (congrArg coinQuote (a.put_sweep_source s u a.d rfl pl placed))
#print axioms PriceCase.gateCostAt
#print axioms PriceCase.coinCostAt
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
