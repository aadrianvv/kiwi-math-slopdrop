import KiwiLean.R412.SearchStaticSweepScan
import KiwiLean.R412.SearchMetadataHeaders
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter Adaptive
def sweepHead (v e c:ℕ) (u:Headers):SweepSource:=⟨v,e,c,u.j,u.N,u.l,u.w,u.bits⟩
private theorem shuffleFee (v e c:ℕ) (t:Headers×ℕ) : (sweepHead v e c t.1).size≤v+e+c+(t.1.j+t.1.l+t.1.w+t.1.N+t.1.bits+t.2) := by
  dsimp only [sweepHead,SweepSource.size];omega
theorem sweepHead_growth {A:Type} {r v e c:A→ℕ} {u:A→Headers×ℕ} (V:VisitGrowth r v) (E:VisitGrowth r e) (C:VisitGrowth r c)
    (H:VisitGrowth r (fun a=>let t:=u a;t.1.j+t.1.l+t.1.w+t.1.N+t.1.bits+t.2)) :
    VisitGrowth r (fun a=>(sweepHead (v a) (e a) (c a) (u a).1).size) :=
  (((V.add E).add C).add H).mono (fun a=>shuffleFee (v a) (e a) (c a) (u a))
theorem compareSweep {V E X:Type} {H:Diagram V E} (C:Code X H) (v e c:ℕ) (u:Headers)
    (V:v=Fintype.card C.X) (E:e=Fintype.card C.E) (M:c=C.m)
    (R:u.j=C.j ∧ u.l=C.l ∧ u.w=C.w ∧ u.N=C.N ∧ u.bits=C.bits) : sweepHead v e c u=formalSweep C := by
  simp only [sweepHead,formalSweep,V,E,M,R.1,R.2.2.2.1,R.2.1,R.2.2.1,R.2.2.2.2]
#print axioms sweepHead_growth
#print axioms compareSweep
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
