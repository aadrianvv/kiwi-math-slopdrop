import KiwiLean.R412.SearchMetadataTerminalHeader
import KiwiLean.R412.SearchMetadataTerminalSetup
import KiwiLean.R412.SearchMetadataGeometryBound
import KiwiLean.R412.SearchMetadataPutOriginal
import KiwiLean.R412.SearchMetadataSubmittedDraw
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option quotPrecheck false
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive BitWork ForestMeter
def slotCost (t:ℕ):=slotBookFee t t t t t
theorem slotCostG {A:Type} {s:A→ℕ} (u:Growing s) : VisitGrowth s (fun a=>slotCost (u.read a)):=by
  let rb (n:Growing s):=8*(n+1)^2*(u+1)+3
  let pr (a b:Growing s):=(1+a*((4*b+1)+2*b+4))*(u+1)+4
  exact (rb (u+4)+rb u+pr u u+pr (u+4) (u*u)+pr u ((u+4)*(u*u))+7).bound
private theorem slotCost_le {x e l M k t:ℕ} (X:x≤t) (E:e≤t) (L:l≤t) (J:M≤t) (K:k≤t):
    slotBookFee x e l M k≤slotCost t:=by
  dsimp only [slotCost,slotBookFee,rangeBookFee,prodReadFee,ForestMeter.crossCost];gcongr
namespace PriceCase
variable {h k:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} (a:PriceCase h k)
    (p:Placement H a.z.2.key) (s:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
local notation "PG" => a.originalPage p s
local notation "D" => ((PG).img.ordinals (PG).keys).1
local notation "C" => a.w.toCode p s a.o List.mem_finRange
local notation "M" => 4096*(C).j
local notation "w" => (PG).img.width
theorem setup_slot_fee :
    (slotBook (D).xs (D).es (C).l M w).2≤slotCost a.terminalSize:=by
  have E:=a.actual_lookup_extent p s;have I:=(a.terminal_components).1
  have X:=(E.x.trans I);have F:=E.e.trans I;have W:=E.k.trans I
  have H:=a.terminal_header_span p s;have L:(C).l≤a.terminalSize:=by have J:=H.2.2.1;omega
  have M0:M≤a.terminalSize:=by have J:=H.2.2.2.1;omega
  exact (slotBook_spec (D).xs (D).es (C).l M w).2.2.trans (slotCost_le X F L M0 W)
theorem setup_dictionary_fee :
    ((PG).img.ordinals (PG).keys).2≤a.ordinalBuildBudget:=a.ordinal_setup_fee p s
theorem setup_geometry_fee (placed:placementBook H a.z.2.key=some p):
    (verifierAt H a.z.2.key w).2+(measuredFinish (verifierBooks p) (D).xs (D).es w (PG).img.rulers (PG).img.sockets (PG).origin).2≤a.geometryAllowance H:=by
  let okay:(∃p,placementBook H a.z.2.key=some p)∧Nonempty a.z.2.key.Cells:=⟨⟨p,placed⟩,inferInstance⟩
  have G:=a.emittedGeometry_polynomial_fee s okay a.d rfl p placed
  have P:=a.put_original_page p s okay a.d rfl placed
  let paid (v:PageMeta H a.z s):ℕ:=(v.prepareGeometry ((v.img.ordinals v.keys).1)).2
  have G₀:paid (PG)≤a.geometryAllowance H:=(congrArg paid P).symm.le.trans G
  have H:=((PG).prepareGeometry_complete D p placed).2
  exact ((Nat.le_add_right _ 6).trans H.symm.le).trans G₀
theorem grid_register_fees (placed:placementBook H a.z.2.key=some p):
    (a.submittedGrid p s).1.length≤a.terminalSize+1 ∧
    (a.submittedGrid p s).2≤3*(a.terminalSize+1)+1:=by
  let g:=(a.expectedPage H s p).regs.gridAlphabet
  have E:g.length=(C).w+1:=(a.expectedRegisters p s placed).gridLength
  have W:g.length≤a.terminalSize+1:=E.le.trans (a.terminal_grid_width p s)
  have V:=cloneWord_val g
  exact ⟨(congrArg List.length V.1).le.trans W,V.2.le.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 W) 1)⟩
#print axioms setup_slot_fee
#print axioms setup_dictionary_fee
#print axioms setup_geometry_fee
#print axioms grid_register_fees
end PriceCase
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end
