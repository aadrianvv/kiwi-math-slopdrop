import KiwiLean.R412.SearchStaticHeaderRead
/-! Observe the actual two runtime register readers through scalar functions of the paid physical source scan. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter Adaptive
variable {h n:ℕ} {V E:Type} {H:Diagram V E} {z:SerialCell h (Fin n)} {s:z.2.key.Script}
def gateQuote (v:SweepSource):ℕ:=(3*v.cols+1)*(v.cols+2)+(2*v.bitHeader+1)+5
def coinQuote (v:SweepSource):ℕ:=registerFee v+(v.reg .words).1
theorem gateQuote_read (v:PageMeta H z s) : (readGateRegisters v).2=gateQuote (sourceScan v).1 := by
  simp only [readGateRegisters_exact,sourceScan_fields,gateQuote]
attribute [local irreducible] SweepSource.reg sourceScan
private theorem scalar_words (a:SweepSource) : a.registers.1.fairBits=(a.reg .words).1 := by
  unfold SweepSource.registers;rfl
attribute [local irreducible] SweepSource.registers
private theorem sameRegisters (v:PageMeta H z s) : (readSupplyRegisters v).1.2=(sourceScan v).1.registers.1 := rfl
attribute [local irreducible] readSupplyRegisters
theorem coinQuote_read (v:PageMeta H z s) :
    (readSupplyRegisters v).2+(readSupplyRegisters v).1.2.fairBits=coinQuote (sourceScan v).1 := by
  let q:=(sourceScan v).1
  have E:(readSupplyRegisters v).1.2.fairBits=(q.reg .words).1:=
    (congrArg CoinRegisters.fairBits (sameRegisters v)).trans (scalar_words q)
  exact congrArg₂ Nat.add (readSupply_fee v) E
theorem gateQuote_growth : VisitGrowth SweepSource.size gateQuote := by
  let x:=Growing.source SweepSource.size
  apply ((3*x+1)*(x+2)+(2*x+1)+5).bound.mono
  intro a
  change (3*a.cols+1)*(a.cols+2)+(2*a.bitHeader+1)+5≤(3*a.size+1)*(a.size+2)+(2*a.size+1)+5
  gcongr <;> dsimp only [SweepSource.size] <;> omega
theorem coinQuote_growth : VisitGrowth SweepSource.size coinQuote :=
  registerFee_growth.add (SweepSource.reg_priced .words).1
#print axioms gateQuote_read
#print axioms coinQuote_read
#print axioms gateQuote_growth
#print axioms coinQuote_growth
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
