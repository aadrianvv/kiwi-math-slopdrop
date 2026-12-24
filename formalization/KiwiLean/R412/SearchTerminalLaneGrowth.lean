import KiwiLean.R412.SearchTerminalCandidateGrowth
import KiwiLean.R412.SearchTerminalScriptOrderUniform

/-! Polynomial cost of the actual occupied-key ordering, not a scan of
all possible numeric positions. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Routing Routing.Diagram.Search.StaticMeter
variable {α : Type} {s : α→ℕ}

theorem binStep_growth {n p w k d : α→ℕ} (hn : VisitGrowth s n) (hp : VisitGrowth s p)
    (hw : VisitGrowth s w) (hk : VisitGrowth s k) (hd : VisitGrowth s d) :
    VisitGrowth s (fun i=>binStepBill (n i) (p i) (w i) (k i) (d i)) := by
  have P₁:VisitGrowth s (fun i=>1+p i*(k i+40*w i+10)):=
    (VisitGrowth.const 1).add (hp.mul ((hk.add ((VisitGrowth.const 40).mul hw)).add (VisitGrowth.const 10)))
  have P₂:VisitGrowth s (fun i=>(p i+1)^2*(n i+1)):=
    ((hp.add (VisitGrowth.const 1)).pow 2).mul (hn.add (VisitGrowth.const 1))
  have Gr:VisitGrowth s (fun i=>groupBill (n i) (p i) (w i) (k i)):=P₁.add P₂
  have A:VisitGrowth s (fun i=>1+p i*p i*(2*d i+4)):=
    (VisitGrowth.const 1).add ((hp.mul hp).mul (((VisitGrowth.const 2).mul hd).add (VisitGrowth.const 4)))
  have B:VisitGrowth s (fun i=>1+3*p i):=(VisitGrowth.const 1).add ((VisitGrowth.const 3).mul hp)
  have C:VisitGrowth s (fun i=>5*(p i+1)*(p i+1)):=
    ((VisitGrowth.const 5).mul (hp.add (VisitGrowth.const 1))).mul (hp.add (VisitGrowth.const 1))
  have D:VisitGrowth s (fun i=>Greedy.pickFee (p i) (d i)):=(((A.add B).add B).add C).add (VisitGrowth.const 7)
  exact ((Gr.add ((VisitGrowth.const 1).add (hp.mul D))).add
    ((hp.add (VisitGrowth.const 1)).mul (hn.add (VisitGrowth.const 1)))).add (VisitGrowth.const 3)

theorem index_growth {w k : α→ℕ} (hw : VisitGrowth s w) (hk : VisitGrowth s k) :
    VisitGrowth s (fun i=>indexWidth (w i)) ∧ VisitGrowth s (fun i=>indexBill (w i) (k i)) := by
  have A:VisitGrowth s (fun i=>3*w i+3):=((VisitGrowth.const 3).mul hw).add (VisitGrowth.const 3)
  have B:VisitGrowth s (fun i=>3*w i+1):=((VisitGrowth.const 3).mul hw).add (VisitGrowth.const 1)
  have C:VisitGrowth s (fun i=>3*w i+2):=((VisitGrowth.const 3).mul hw).add (VisitGrowth.const 2)
  have D:VisitGrowth s (fun i=>3*(3*w i+2)+3):=((VisitGrowth.const 3).mul C).add (VisitGrowth.const 3)
  have P := hk.add ((hk.add (qu_growth hw)).add (VisitGrowth.const 4))
  have Q := ((P.add (inv_growth B)).add (qu_growth C)).add ((VisitGrowth.const 200).mul (D.pow 2))
  exact ⟨((VisitGrowth.const 3).mul A).add (VisitGrowth.const 3),Q.add (VisitGrowth.const 3)⟩

theorem lane_growth {n p q w k d : α→ℕ} (hn : VisitGrowth s n) (hp : VisitGrowth s p) (hq : VisitGrowth s q)
    (hw : VisitGrowth s w) (hk : VisitGrowth s k) (hd : VisitGrowth s d) :
    VisitGrowth s (fun i=>laneBill (n i) (p i) (q i) (w i) (k i) (d i)) := by
  let I:=fun i=>indexWidth (w i)
  let J:=fun i=>indexBill (w i) (k i)
  let R:=fun i=>J i+25*(I i+4)+(I i+2)+4
  let W:=fun i=>I i+4
  have IJ:=index_growth hw hk
  have IG:VisitGrowth s I:=IJ.1
  have JG:VisitGrowth s J:=IJ.2
  have WG:VisitGrowth s W:=IG.add (VisitGrowth.const 4)
  have RG:VisitGrowth s R:=((JG.add ((VisitGrowth.const 25).mul WG)).add (IG.add (VisitGrowth.const 2))).add (VisitGrowth.const 4)
  have A:VisitGrowth s (fun i=>1+p i*(k i+3)):=(VisitGrowth.const 1).add (hp.mul (hk.add (VisitGrowth.const 3)))
  have B:VisitGrowth s (fun i=>1+q i*(J i+2)):=(VisitGrowth.const 1).add (hq.mul (JG.add (VisitGrowth.const 2)))
  have C:VisitGrowth s (fun i=>1+q i*(20*I i+4)):=(VisitGrowth.const 1).add (hq.mul (((VisitGrowth.const 20).mul IG).add (VisitGrowth.const 4)))
  have D:VisitGrowth s (fun i=>25*(I i+3)):=(VisitGrowth.const 25).mul (IG.add (VisitGrowth.const 3))
  have E:VisitGrowth s (fun i=>1+q i*(R i+2)):=(VisitGrowth.const 1).add (hq.mul (RG.add (VisitGrowth.const 2)))
  have F:VisitGrowth s (fun i=>1+q i*(2+q i*(40*W i+6))):=
    (VisitGrowth.const 1).add (hq.mul ((VisitGrowth.const 2).add (hq.mul (((VisitGrowth.const 40).mul WG).add (VisitGrowth.const 6)))))
  have H:VisitGrowth s (fun i=>1+q i*binStepBill (n i) (q i) (W i) (R i) (d i)):=
    (VisitGrowth.const 1).add (hq.mul (binStep_growth hn hq WG RG hd))
  exact ((((((A.add B).add C).add D).add E).add F).add H).add (VisitGrowth.const 4)

#print axioms lane_growth
end KiwiLean.R412.BitWork
