import KiwiLean.R412.SearchMetadataTerminalScalars
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 150000
set_option quotPrecheck false
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive BitWork ForestMeter
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (s:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
local notation "PG" => a.originalPage p s
local notation "S" => (PG).img
local notation "D" => ((S).ordinals (PG).keys).1
local notation "C" => a.w.toCode p s a.o List.mem_finRange
local notation "Z" => ((S).testDesk D ((C).l+1)).1
local notation "M" => 4096*(C).j
theorem intBillMono {i j r v:ℕ} (h:i≤j) (H:r≤v):intTapeBill i r≤ intTapeBill j v:=by unfold intTapeBill invBill;gcongr
private theorem logPlusMono {i j:ℕ} (h:i≤j):logPlusBill i≤logPlusBill j:=by unfold logPlusBill logTick;gcongr
theorem terminal_grid_width : (C).w+1≤a.terminalSize+1:=by
  have B:=a.preflightHead_actual p s
  rw [←B.2.2.1]
  dsimp only [terminalSize,headTally];omega
theorem terminal_header_words :
    ∀i,PaidBound (a.terminalSize+1) a.terminalTime (ConstantCost.inWords M (C).N (D).es.data.length (C).l
      (Z).names.data.length (D).xs.data.length (Fintype.card a.z.2.key.Nodes)
      (normalizedRead ((S).bRat,(S).bRat.width+3)) (normalizedRead ((S).delta,(S).delta.width+3))
      (normalizedRead ((S).K,(S).K.width+3)) i):=by
  let t:=a.terminalSize;let u:=a.terminalTime;let extra:=Fintype.card a.z.2.key.Nodes
  have Y:=a.terminal_header_span p s;have H:=a.terminal_components;have valS:=a.terminal_static_scalars p s
  have B:=a.preflightHead_actual p s;have F:=finiteFlags_le a.z.2.key
  have n:(C).N+2≤t:=by rw [←B.2.2.2.1];dsimp only [t,terminalSize,headTally];omega
  have ec:(D).es.data.length=Fintype.card a.z.2.key.Cells:=(a.metadata_live_sizes p s).2.2.1
  have e:(D).es.data.length+2≤t:=by rw [ec];have K:=F.1;dsimp only [t,terminalSize];omega
  have x:(D).xs.data.length=a.m:=(a.metadata_live_sizes p s).1
  have U:s.1.val≤finiteFlags h:=(Nat.le_of_lt_succ s.1.isLt).trans F.2.2.2
  have j:(C).l+1≤a.headTally+1:=by rw [←B.2.1];unfold headTally;omega
  have z:(Z).names.data.length≤finiteFlags h*(a.headTally+1):=(a.testNames_length p s).le.trans (Nat.mul_le_mul U j)
  have g:2*(Z).names.data.length*(D).xs.data.length≤2*(finiteFlags h*(a.headTally+1))*a.m:=by rw [x];gcongr
  have dep:2*(Z).names.data.length*(D).xs.data.length+1+extra+2≤t:=by
    have X:extra≤finiteFlags h:=F.2.1;dsimp only [t,terminalSize];omega
  have N:normalizedCap t≤u:=by dsimp only [u,terminalTime,t];omega
  have fc (n:ℕ) (H:n≤t):intTapeBill n 1≤u:=by
    have p:=intBillMono (r:=1) (v:=1) H le_rfl
    exact p.trans (by change fixedInt t≤u;dsimp only [u,terminalTime,t];omega)
  have M0:M+2≤t:=Y.2.2.2.1
  have L:(C).l+3≤t:=Y.2.2.1
  refine ConstantCost.headers_work _ _ _ _ _ _ _ _ _ _ _ _ (bound_weaken valS.2.2.1 le_rfl N)
    (bound_weaken valS.2.2.2.1 le_rfl N) (bound_weaken valS.2.2.2.2 le_rfl N)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (fc _ (by omega)) (fc _ (by omega)) (fc _ (by omega)) (fc _ (by omega)) ?_
  have X:extra≤t:=by omega
  have l:=logPlusMono (show 2*(Z).names.data.length*(D).xs.data.length≤t by omega)
  apply (intBillMono (j:=t) (v:=logPlusBill t+t+2) (by omega) (by omega)).trans
  change depthRegister t≤u
  dsimp only [u,terminalTime,t];omega
#print axioms terminal_header_words
#print axioms terminal_grid_width
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
end
