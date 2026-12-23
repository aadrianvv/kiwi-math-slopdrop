import KiwiLean.R412.SearchStaticNumericSeeds
import KiwiLean.R412.SearchRawDeck
/-! Compute every scalar Code header from measured source and label
counts. `bits` uses the full typed label carrier, never the number of
live labels. The potentially large integers are built by charged
unary tape circuits with polynomial values, including the scale radix. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork
variable {A:Type} {s:A→ℕ}
structure HeaderCalc (A:Type) where
  depth : UCalc A
  levels : UCalc A
  window : UCalc A
  last : UCalc A
  bits : UCalc A
def headerCalc (h i:ℕ) (n D labels:UCalc A) : HeaderCalc A :=
  let B:=directions h;let twice:=op2 unaryMul (lit 2) n
  let l:=op2 ceilingLog (lit 2) twice
  let j:=op2 unaryMul (lit ((B+1)^2)) l
  let n2:=op2 unaryPow n (lit 2)
  let w:=op2 ceilingLog (lit 2) (op2 unaryMul (lit 4) n2)
  let K:=costU h i n D
  let U:=op2 unaryAdd (op2 unaryAdd (op2 unaryAdd (op2 unaryAdd K (lit (B+1)))
    (op2 unaryMul (scaleTower B n) n2)) n2) labels
  let bits:=op2 unaryAdd (lit 65) (op2 unaryMul (lit 30) (op2 ceilingLog (lit 2) U))
  ⟨j,l,w,scaleLast B n,bits⟩
theorem headerCalc_val (h i:ℕ) (n D labels:UCalc A) (a:A):
    let H:=headerCalc h i n D labels;let m:=(n a).1;let B:=directions h
    let K:=10^14*(B+1)^8*(extent h)^2*Stretch.allowance 55296 3 m*distanceUnit h i (D a).1
    (H.depth a).1=ScaleTable.depth m B ∧ (H.levels a).1=Perturbation.levels m ∧
    (H.window a).1=Nat.clog 2 (4*m^2) ∧ (H.last a).1=ScaleTable.last m B ∧
    (H.bits a).1=Tests.blockBits (Nat.clog 2 (K+(B+1)+ScaleTable.base m B*m^2+m^2+(labels a).1)) := by
  simp only [headerCalc,op2,lit,(unaryMul_val ..).1,(unaryAdd_val ..).1,unaryPow_val,ceilingLog_val,
    costU_val,scaleTower_val,scaleLast_val,ScaleTable.depth,Perturbation.levels,Tests.blockBits,and_self]
theorem headerCalc_ok (h i:ℕ) (n D labels:UCalc A) (N:Metered s n) (DD:Metered s D) (I:Metered s labels):
    let U:=headerCalc h i n D labels
    Metered s U.depth ∧ Metered s U.levels ∧ Metered s U.window ∧ Metered s U.last ∧ Metered s U.bits := by
  let B:=directions h
  have two:=times_ok (lit_ok (s:=s) 2) N
  have lg:=log_ok (lit_ok (s:=s) 2) two
  have sq:=power_const_ok N 2
  exact ⟨times_ok (lit_ok _) lg,lg,log_ok (lit_ok _) (times_ok (lit_ok _) sq),last_ok N B,
    plus_ok (lit_ok _) (times_ok (lit_ok _) (log_ok (lit_ok _) (plus_ok (plus_ok (plus_ok
       (plus_ok (costU_ok h i n D N DD) (lit_ok _)) (times_ok (tower_ok N B) sq)) sq) I)))⟩
structure Headers where
  j : ℕ
  l : ℕ
  w : ℕ
  N : ℕ
  bits : ℕ
def gatherHeaders (c:HeaderCalc A) (a:A):Headers×ℕ:=
  let j:=c.depth a;let l:=c.levels a;let w:=c.window a;let N:=c.last a;let b:=c.bits a
  (⟨j.1,l.1,w.1,N.1,b.1⟩,j.2+l.2+w.2+N.2+b.2+6)
theorem gatherHeaders_ok (c:HeaderCalc A) (H:Metered s c.depth ∧ Metered s c.levels ∧
    Metered s c.window ∧ Metered s c.last ∧ Metered s c.bits):
    VisitGrowth s (fun a=>let u:=gatherHeaders c a;u.1.j+u.1.l+u.1.w+u.1.N+u.1.bits+u.2) :=
  ((((H.1.1.add H.2.1.1).add H.2.2.1.1).add H.2.2.2.1.1).add H.2.2.2.2.1).add
    (((((H.1.2.add H.2.1.2).add H.2.2.1.2).add H.2.2.2.1.2).add H.2.2.2.2.2).add (VisitGrowth.const 6))
def headers (h i m D L:ℕ):Headers×ℕ := gatherHeaders (headerCalc h i (lit m) (lit D) (lit L)) ()
theorem headers_growth (h i:ℕ): ∃j,∀m D L,let u:=headers h i m D L;u.1.j+u.1.l+u.1.w+u.1.N+u.1.bits+u.2≤(m+D+L+2)^j := by
  let A:=ℕ×ℕ×ℕ;let s:A→ℕ:=fun a=>a.1+a.2.1+a.2.2
  let m:UCalc A:=copyU fun a=>a.1;let d:UCalc A:=copyU fun a=>a.2.1;let l:UCalc A:=copyU fun a=>a.2.2
  have M:Metered s m:=copyU_ok (VisitGrowth.small (fun a=>by dsimp only [s];omega))
  have D:Metered s d:=copyU_ok (VisitGrowth.small (fun a=>by dsimp only [s];omega))
  have L:Metered s l:=copyU_ok (VisitGrowth.small (fun a=>by dsimp only [s];omega))
  obtain ⟨j,J⟩:=gatherHeaders_ok (headerCalc h i m d l) (headerCalc_ok h i m d l M D L)
  exact ⟨j,fun x y z=>J (x,y,z)⟩
#print axioms headerCalc_val
#print axioms headers_growth
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
