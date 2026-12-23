import KiwiLean.R412.SearchStaticBinaryCut
import KiwiLean.R412.SearchStaticSeedCalc
import KiwiLean.R412.SearchMetadataClockSeeds
import KiwiLean.R412.RoundSuccess
/-! Read all finite clock/paint/grid registers, including the total number of
fair bits. The offset alphabet is emitted as **one followed by zeroes**
(in little endian); the implementation never enumerates its 2^w members. -/
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 4096
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork Adaptive Bump.Exact Perturbation.Exact
variable {A:Type} {s:A→ℕ}
theorem cutCalc_ok {a b:UCalc A} (ha:Metered s a) (hb:Metered s b) : Metered s (op2 binaryCut a b) := by
  let k:=fun z:ℕ=>VisitGrowth.const (r:=s) z
  have P:VisitGrowth s (fun x=>1+((a x).1+1)*(b x).1):=(k 1).add ((ha.1.add (k 1)).mul hb.1)
  let f:A→ℕ:=fun x=>(a x).1+(b x).1
  have Q:=compose f binaryCutBill (ha.1.add hb.1) binaryCut_growth
  constructor
  · exact P.mono (fun x=>(binaryCut_exact (a x).1 (b x).1).le)
  · apply (((ha.2.add hb.2).add Q).add (k 4)).mono
    intro x;exact Nat.add_le_add_right (Nat.add_le_add_left (binaryCut_fee _ _ (f x) (Nat.le_add_right ..) (Nat.le_add_left ..)) _) 4
inductive CoinReg | A | M | R | T | t | words deriving DecidableEq
local infixl:65 " ⊞ " => op2 unaryAdd
local infixl:70 " ⊠ " => op2 unaryMul
def coinCalc (v edge m j N l w:UCalc A) (q:CoinReg):UCalc A :=
  let a:=op2 binaryCut N v
  let M:=lit 4096 ⊠ j
  let R:=lit 2048 ⊠ m ⊠ (a ⊠ a) ⊞ lit 1
  let T:=lit 2 ⊠ (R ⊠ ((N ⊞ lit 1) ⊠ ((M ⊠ v) ⊞ lit 2)))
  let t:=lit 2 ⊠ (l ⊞ lit 4)
  let clock:=((M ⊞ lit 5) ⊠ v ⊠ M ⊠ T ⊠ (M ⊠ v ⊞ lit 2)) ⊠ (N ⊞ lit 1) ⊠ R
  let paint:=(M ⊞ lit 5) ⊠ v ⊠ M ⊠ t ⊠ (l ⊞ lit 4)
  let grid:=w ⊠ (edge ⊠ ((l ⊞ lit 4) ⊠ (M ⊠ v)))
  match q with
  | .A=>a | .M=>M | .R=>R | .T=>T | .t=>t | .words=>clock ⊞ (paint ⊞ grid)
def coinValue (v e m j N l w:ℕ) (q:CoinReg):ℕ:=
  let M:=4096*j;let a:=cutBound N v;let T:=RandomClock.attempts v M N m;let t:=2*(l+4)
  match q with
  | .A=>a | .M=>M | .R=>outer m a | .T=>T | .t=>t | .words=>supplyBits v e M N m l w T t
theorem coinCalc_value (v e m j N l w:UCalc A) (q:CoinReg) (x:A) :
    (coinCalc v e m j N l w q x).1=coinValue (v x).1 (e x).1 (m x).1 (j x).1 (N x).1 (l x).1 (w x).1 q := by
  cases q <;> simp only [coinCalc,coinValue,op2,lit,(unaryAdd_val ..).1,(unaryMul_val ..).1,binaryCut_exact,
    outer,pow_two,RandomClock.attempts,supplyBits,RandomClock.tapeBits,Kit.bits,paintBits]
theorem coinCalc_ok (v e m j N l w:UCalc A) (V:Metered s v) (E:Metered s e) (C:Metered s m)
    (J:Metered s j) (Z:Metered s N) (L:Metered s l) (W:Metered s w) (q:CoinReg) :
    Metered s (coinCalc v e m j N l w q) := by
  let a:=op2 binaryCut N v;let M:=lit 4096 ⊠ j
  let R:=lit 2048 ⊠ m ⊠ (a ⊠ a) ⊞ lit 1
  let T:=lit 2 ⊠ (R ⊠ ((N ⊞ lit 1) ⊠ ((M ⊠ v) ⊞ lit 2)))
  let t:=lit 2 ⊠ (l ⊞ lit 4)
  have ha:Metered s a:=cutCalc_ok Z V
  have hM:Metered s M:=times_ok (lit_ok _) J
  have hR:Metered s R:=plus_ok (times_ok (times_ok (lit_ok _) C) (times_ok ha ha)) (lit_ok _)
  have hT:Metered s T:=times_ok (lit_ok _) (times_ok hR (times_ok (plus_ok Z (lit_ok _)) (plus_ok (times_ok hM V) (lit_ok _))))
  have ht:Metered s t:=times_ok (lit_ok _) (plus_ok L (lit_ok _))
  cases q with
  | A=>exact ha | M=>exact hM | R=>exact hR | T=>exact hT | t=>exact ht
  | words=>
    change Metered s ((((M ⊞ lit 5) ⊠ v ⊠ M ⊠ T ⊠ (M ⊠ v ⊞ lit 2)) ⊠ (N ⊞ lit 1) ⊠ R)
      ⊞ (((M ⊞ lit 5) ⊠ v ⊠ M ⊠ t ⊠ (l ⊞ lit 4)) ⊞ (w ⊠ (e ⊠ ((l ⊞ lit 4) ⊠ (M ⊠ v))))))
    let mv:=times_ok hM V
    let base:=times_ok (times_ok (plus_ok hM (lit_ok 5)) V) hM
    let count:=plus_ok mv (lit_ok 2)
    let clock:=times_ok (times_ok (times_ok (times_ok base hT) count) (plus_ok Z (lit_ok 1))) hR
    let heights:=plus_ok L (lit_ok 4)
    let paint:=times_ok (times_ok base ht) heights
    let grid:=times_ok W (times_ok E (times_ok heights mv))
    exact plus_ok clock (plus_ok paint grid)
structure SweepSource where
  vertices:ℕ
  edges:ℕ
  cols:ℕ
  depth:ℕ
  levels:ℕ
  paint:ℕ
  window:ℕ
  bitHeader:ℕ
def SweepSource.size (a:SweepSource):ℕ:=a.vertices+a.edges+a.cols+a.depth+a.levels+a.paint+a.window+a.bitHeader
def SweepSource.reg (a:SweepSource) (q:CoinReg):ℕ×ℕ:=
  coinCalc (copyU SweepSource.vertices) (copyU SweepSource.edges) (copyU SweepSource.cols) (copyU SweepSource.depth)
    (copyU SweepSource.levels) (copyU SweepSource.paint) (copyU SweepSource.window) q a
theorem SweepSource.reg_val (a:SweepSource) (q:CoinReg) :
    (a.reg q).1=coinValue a.vertices a.edges a.cols a.depth a.levels a.paint a.window q :=
  coinCalc_value (copyU SweepSource.vertices) (copyU SweepSource.edges) (copyU SweepSource.cols) (copyU SweepSource.depth)
    (copyU SweepSource.levels) (copyU SweepSource.paint) (copyU SweepSource.window) q a
theorem SweepSource.reg_priced (q:CoinReg) : Metered SweepSource.size (fun a=>a.reg q) := by
  let v:=fun (f:SweepSource→ℕ) (H:∀a,f a≤a.size)=>copyU_ok (s:=SweepSource.size) (VisitGrowth.small H)
  apply coinCalc_ok
  all_goals apply v;intro a;dsimp [SweepSource.size];omega
structure CoinRegisters where
  cut:ℕ
  M:ℕ
  outer:ℕ
  attempts:ℕ
  paintTries:ℕ
  fairBits:ℕ
  gridAlphabet:Word
def SweepSource.registers (a:SweepSource):CoinRegisters×ℕ:=
  let A:=a.reg .A;let M:=a.reg .M;let R:=a.reg .R;let T:=a.reg .T;let t:=a.reg .t;let bits:=a.reg .words
  let grid:=powerBit a.window
  (⟨A.1,M.1,R.1,T.1,t.1,bits.1,grid.1⟩,A.2+M.2+R.2+T.2+t.2+bits.2+grid.2+11)
theorem SweepSource.registers_exact (a:SweepSource):
    let c:=a.registers.1
    let x:=a.vertices;let e:=a.edges;let m:=a.cols;let N:=a.levels;let l:=a.paint;let w:=a.window
    let M:=4096*a.depth;let A:=cutBound N x;let T:=RandomClock.attempts x M N m;let t:=2*(l+4)
    c.cut=A ∧ c.M=M ∧ c.outer=outer m A ∧ c.attempts=T ∧ c.paintTries=t ∧ c.fairBits=supplyBits x e M N m l w T t ∧
      value c.gridAlphabet=2^w ∧ c.gridAlphabet.length=w+1 := by
  simp only [registers,reg_val,coinValue,(powerBit_spec _).1,(powerBit_spec _).2.1,and_self]
theorem SweepSource.registers_budget : VisitGrowth SweepSource.size (fun a=>a.registers.2) := by
  let p:=fun q:CoinReg=>Growing.mk _ (reg_priced q).2
  have U:VisitGrowth SweepSource.size SweepSource.window:=VisitGrowth.small fun a=>by dsimp only [SweepSource.size];omega
  let w:Growing SweepSource.size:=⟨_,U⟩
  apply (p .A+p .M+p .R+p .T+p .t+p .words+(2*w+2)+11).bound.mono
  intro a;change a.registers.2≤(a.reg .A).2+(a.reg .M).2+(a.reg .R).2+(a.reg .T).2+(a.reg .t).2+(a.reg .words).2+(2*a.window+2)+11
  simp only [registers,(powerBit_spec _).2.2,le_refl]
#print axioms coinCalc_value
#print axioms SweepSource.registers_exact
#print axioms SweepSource.registers_budget
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter

