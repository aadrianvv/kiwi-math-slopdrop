import KiwiLean.R412.SearchMetadataChargeLocal
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option linter.unusedSimpArgs false
namespace KiwiLean.R412.BitWork
open Routing Frame.Stored Diagram.Search Diagram.Search.StaticMeter Diagram.Search.ForestMeter
namespace ChargeCircuit
variable {A:Type} {s:A→ℕ}
def c_layerUnit (n:Growing s):Growing s:=
  n*(2*(n+1)+2)+1
theorem read_layerUnit (n:Growing s) (x:A):(c_layerUnit n).read x=BFSWork.layerUnit (n.read x):=by
  simp only [c_layerUnit,BFSWork.layerUnit,add_read,mul_read,pow_read,nat_read,ceiling_read];rfl
def c_hitUnit (n m:Growing s):Growing s:=
  (1+m*c_layerUnit n)+(n+1)+(m+1)+2
theorem read_hitUnit (n m:Growing s) (x:A):(c_hitUnit n m).read x=BFSWork.hitUnit (n.read x) (m.read x):=by
  simp only [c_hitUnit,BFSWork.hitUnit,add_read,mul_read,pow_read,nat_read,ceiling_read,read_layerUnit];rfl
def c_rateSourceBill (v:Growing s):Growing s:=
  (v+1)*c_hitUnit v v+(v+1)+1
theorem read_rateSourceBill (v:Growing s) (x:A):(c_rateSourceBill v).read x=rateSourceBill (v.read x):=by
  simp only [c_rateSourceBill,rateSourceBill,add_read,mul_read,pow_read,nat_read,ceiling_read,read_hitUnit];rfl
def c_tableStep (n e N L:Growing s):Growing s:=
  let W := (n+1)*(L*N+2)
  let C := 20*(e+1)*(W+1)+10
  1+W*(C+3)+5*W+7
theorem read_tableStep (n e N L:Growing s) (x:A):(c_tableStep n e N L).read x=tableStep (n.read x) (e.read x) (N.read x) (L.read x):=by
  simp only [c_tableStep,tableStep,add_read,mul_read,pow_read,nat_read,ceiling_read];rfl
def c_rateTargetBill (n N a:Growing s):Growing s:=
  2+n*c_tableStep n a N n+(1+4*((n+1)*(n*N+1)))+5
theorem read_rateTargetBill (n N a:Growing s) (x:A):(c_rateTargetBill n N a).read x=rateTargetBill (n.read x) (N.read x) (a.read x):=by
  simp only [c_rateTargetBill,rateTargetBill,add_read,mul_read,pow_read,nat_read,ceiling_read,read_tableStep];rfl
def c_invBill (w:Growing s):Growing s:=
  500*(w+2)^3+3
theorem read_invBill (w:Growing s) (x:A):(c_invBill w).read x=invBill (w.read x):=by
  simp only [c_invBill,invBill,add_read,mul_read,pow_read,nat_read,ceiling_read];rfl
def c_qUnit (w:Growing s):Growing s:=
  40000*(w+2)^3
theorem read_qUnit (w:Growing s) (x:A):(c_qUnit w).read x=qUnit (w.read x):=by
  simp only [c_qUnit,qUnit,add_read,mul_read,pow_read,nat_read,ceiling_read];rfl
def c_quotCap (w:Growing s):Growing s:=
  c_invBill w+c_qUnit (w+1)+3
theorem read_quotCap (w:Growing s) (x:A):(c_quotCap w).read x=quotCap (w.read x):=by
  simp only [c_quotCap,quotCap,add_read,mul_read,pow_read,nat_read,ceiling_read,read_invBill,read_qUnit];rfl
def c_intTapeBill (B K:Growing s):Growing s:=
  K+(1+B*(25*(B+3)+4))+c_invBill (B+1)+3
theorem read_intTapeBill (B K:Growing s) (x:A):(c_intTapeBill B K).read x=intTapeBill (B.read x) (K.read x):=by
  simp only [c_intTapeBill,intTapeBill,add_read,mul_read,pow_read,nat_read,ceiling_read,read_invBill];rfl
def c_ratioTapeBill (B K:Growing s):Growing s:=
  2*c_intTapeBill B K+c_quotCap (B+2)+3
theorem read_ratioTapeBill (B K:Growing s) (x:A):(c_ratioTapeBill B K).read x=ratioTapeBill (B.read x) (K.read x):=by
  simp only [c_ratioTapeBill,ratioTapeBill,add_read,mul_read,pow_read,nat_read,ceiling_read,read_quotCap,read_intTapeBill];rfl
def c_terminalCompareBill (W:Growing s):Growing s:=
  c_qUnit W+5*(3*W+2)+7
theorem read_terminalCompareBill (W:Growing s) (x:A):(c_terminalCompareBill W).read x=terminalCompareBill (W.read x):=by
  simp only [c_terminalCompareBill,terminalCompareBill,add_read,mul_read,pow_read,nat_read,ceiling_read,read_qUnit];rfl
def c_rateStepBill (n v B K:Growing s):Growing s:=
  2*K+c_ratioTapeBill B K+c_terminalCompareBill (3*(B+3)+1)+2+(2*B+1)+4*(n+v+1)
theorem read_rateStepBill (n v B K:Growing s) (x:A):(c_rateStepBill n v B K).read x=rateStepBill (n.read x) (v.read x) (B.read x) (K.read x):=by
  simp only [c_rateStepBill,rateStepBill,add_read,mul_read,pow_read,nat_read,ceiling_read,read_ratioTapeBill,read_terminalCompareBill];rfl
def c_allBill (n L:Growing s):Growing s:=
  1+n*(L+3)
theorem read_allBill (n L:Growing s) (x:A):(c_allBill n L).read x=allBill (n.read x) (L.read x):=by
  simp only [c_allBill,allBill,add_read,mul_read,pow_read,nat_read,ceiling_read];rfl
def c_middleBill (n P K:Growing s):Growing s:=
  K+P*(n+1)+2
theorem read_middleBill (n P K:Growing s) (x:A):(c_middleBill n P K).read x=middleBill (n.read x) (P.read x) (K.read x):=by
  simp only [c_middleBill,middleBill,add_read,mul_read,pow_read,nat_read,ceiling_read];rfl
def c_ribbonBill (n P K:Growing s):Growing s:=
  K+c_middleBill n P K+10*(P+2)^2*(n+1)
theorem read_ribbonBill (n P K:Growing s) (x:A):(c_ribbonBill n P K).read x=ribbonBill (n.read x) (P.read x) (K.read x):=by
  simp only [c_ribbonBill,ribbonBill,add_read,mul_read,pow_read,nat_read,ceiling_read,read_middleBill];rfl
def c_freshBill (n P K:Growing s):Growing s:=
  c_middleBill n P K+5*(P+1)*(n+1)
theorem read_freshBill (n P K:Growing s) (x:A):(c_freshBill n P K).read x=freshBill (n.read x) (P.read x) (K.read x):=by
  simp only [c_freshBill,freshBill,add_read,mul_read,pow_read,nat_read,ceiling_read,read_middleBill];rfl
def c_disjointBill (n f P K:Growing s):Growing s:=
  2*c_middleBill n P K+5*(2*P+f+1)*(n+1)
theorem read_disjointBill (n f P K:Growing s) (x:A):(c_disjointBill n f P K).read x=disjointBill (n.read x) (f.read x) (P.read x) (K.read x):=by
  simp only [c_disjointBill,disjointBill,add_read,mul_read,pow_read,nat_read,ceiling_read,read_middleBill];rfl
def c_coverBill (n f y P K:Growing s):Growing s:=
  (1+y*(n+y+5))+(1+f*(c_middleBill n P K+3*(P+1)*(n+1)+3))+3
theorem read_coverBill (n f y P K:Growing s) (x:A):(c_coverBill n f y P K).read x=coverBill (n.read x) (f.read x) (y.read x) (P.read x) (K.read x):=by
  simp only [c_coverBill,coverBill,add_read,mul_read,pow_read,nat_read,ceiling_read,read_middleBill];rfl
def c_topologyBill (n f y P K:Growing s):Growing s:=
  c_allBill y (c_allBill y (4*(n+y+1)))+c_allBill f (c_ribbonBill n P K)+
  c_allBill f (c_allBill n (c_allBill y (c_freshBill n P K)))+
  c_allBill f (c_allBill f (c_allBill n (c_disjointBill n f P K)))+
  c_allBill n (c_coverBill n f y P K)+8
theorem read_topologyBill (n f y P K:Growing s) (x:A):(c_topologyBill n f y P K).read x=topologyBill (n.read x) (f.read x) (y.read x) (P.read x) (K.read x):=by
  simp only [c_topologyBill,topologyBill,add_read,mul_read,pow_read,nat_read,ceiling_read,read_allBill,read_ribbonBill,read_freshBill,read_disjointBill,read_coverBill];rfl
def c_feeBill (f P K L B N:Growing s):Growing s:=
  c_allBill f (1+P*(L+4*(B+N+1)+3)+K+3*P+2)
theorem read_feeBill (f P K L B N:Growing s) (x:A):(c_feeBill f P K L B N).read x=feeBill (f.read x) (P.read x) (K.read x) (L.read x) (B.read x) (N.read x):=by
  simp only [c_feeBill,feeBill,add_read,mul_read,pow_read,nat_read,ceiling_read,read_allBill];rfl
def c_examineBill (n f y v N B P K L A:Growing s):Growing s:=
  c_topologyBill n f y P K+c_feeBill f P K L B N+c_arcBill f P K L+
  (2+v*v*c_rateStepBill n v (ceiling v (n*N)) (ceiling (c_rateSourceBill v) (c_rateTargetBill n N A)))+3
theorem read_examineBill (n f y v N B P K L arcs:Growing s) (x:A):(c_examineBill n f y v N B P K L arcs).read x=examineBill (n.read x) (f.read x) (y.read x) (v.read x) (N.read x) (B.read x) (P.read x) (K.read x) (L.read x) (arcs.read x):=by
  simp only [c_examineBill,examineBill,add_read,mul_read,pow_read,nat_read,ceiling_read,read_arcBill,read_rateSourceBill,read_rateTargetBill,read_rateStepBill,read_topologyBill,read_feeBill];rfl
#print axioms read_examineBill
end ChargeCircuit
end KiwiLean.R412.BitWork
