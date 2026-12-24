import KiwiLean.R412.SearchStaticSweepScan
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter Adaptive
variable {h n:ℕ} {V E:Type} {H:Diagram V E}
structure CoinReads {X:Type} (C:Code X H) (p:SweepSource×CoinRegisters):Prop where
  src:p.1=formalSweep C
  cut:p.2.cut=cutBound C.N (Fintype.card C.X)
  width:p.2.M=4096*C.j
  rounds:p.2.outer=outer C.m p.2.cut
  inner:p.2.attempts=C.steps
  paint:p.2.paintTries=2*(C.l+4)
  words:p.2.fairBits=C.words
  grid:value p.2.gridAlphabet=2^C.w
  gridLength:p.2.gridAlphabet.length=C.w+1
  nonzero:0<p.1.cols ∧ 0<p.2.M ∧ 0<p.2.cut
theorem clockSourceReads {X:Type} (C:Code X H) {z:SerialCell h (Fin n)} {s:z.2.key.Script} (imageV:PageMeta H z s)
    (F:(sourceScan imageV).1=formalSweep C):CoinReads C (readSupplyRegisters imageV).1 := by
  change CoinReads C ((sourceScan imageV).1,(sourceScan imageV).1.registers.1)
  rw [F]
  let a:=formalSweep C;let v:=a.registers.1
  have S:=a.registers_exact
  have T:v.cut=cutBound C.N (Fintype.card C.X):=S.1
  have M:v.M=4096*C.j:=S.2.1
  have R:v.outer=outer C.m v.cut:=by rw [T];exact S.2.2.1
  have mPos:0<C.m:=Nat.lt_of_le_of_lt (Nat.zero_le _) (C.scales.coor.base 0 C.base C.base).isLt
  have cPos:0<v.cut:=T.symm ▸ (by unfold cutBound;omega)
  exact ⟨rfl,T,M,R,S.2.2.2.1,S.2.2.2.2.1,S.2.2.2.2.2.1,
    S.2.2.2.2.2.2.1,S.2.2.2.2.2.2.2,⟨mPos,M.symm ▸ C.positive,cPos⟩⟩
#print axioms clockSourceReads
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
