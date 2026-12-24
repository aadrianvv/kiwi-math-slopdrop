import KiwiLean.R412.SearchTapeReportDevice
import KiwiLean.R412.SearchTapeReportCosts
/-! Invoke the actual stored report on a canonical retained stage. The
direction and bound widths are consequences of the paid raw fields, never
a hypothesis supplied by the graph algorithm. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 230000
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact Perturbation.Exact Adaptive
variable {X I E L A:Type} {m N:ℕ} {n:E→ℕ}
variable [Fintype X] [DecidableEq X] [Fintype E]
theorem ReportDevice.values_from_paid_rails (p:ReportDevice X I E L N m n)
    (T:Tables X I L E N m n) (Z:Menu X I E A) (H:p.Models T Z)
    (M l:ℕ) (pos:0<M) (v:TapeRow m) (ok:v.ok) (t:TapeStage X M) (can:t.Canonical)
    (tag:Fin M×X→Fin M×X→Bool×ℕ) (len:p.xs.length=Fintype.card X)
    (raw denom part bound:QueryCap) (right:ℕ)
    (R:∀e x,raw.Holds (p.raw e x)) (D:denom.Holds p.D) (G:∀e,(p.right e).2≤right)
    (metric:∀j e x y,part.Holds (p.face.paidMetric p.rank M v j e x y))
    (B:bound.Holds p.face.bound) :
    let stage:=t.mean pos p.eq tag
    (p.reportSheet M l v t).1.Reads p.eq p.edge (Z.report T l ⟨v.point,some stage,0⟩ stage) := by
  let c:=dirCap raw denom part right
  have P (i e x y):c.Holds (p.directionsAt M v i e x y):=p.dir_caps M v raw denom part right R D G metric i e x y
  let w:=c.width+bound.width; let f:=c.fee+bound.fee
  exact p.build_reads T Z H M l pos v ok t can tag w f len
    (fun i e x y=>⟨(P i e x y).2.1.trans (Nat.le_add_right ..),(P i e x y).2.2.trans (Nat.le_add_right ..)⟩)
    (B.2.1.trans (Nat.le_add_left ..)) (B.2.2.trans (Nat.le_add_left ..))
#print axioms ReportDevice.values_from_paid_rails
end KiwiLean.R412.BitWork
