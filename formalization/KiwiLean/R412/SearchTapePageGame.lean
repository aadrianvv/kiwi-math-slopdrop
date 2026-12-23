import KiwiLean.R412.SearchTapeClockProgram
import KiwiLean.R412.SearchTapeClockTopology
import KiwiLean.R412.SearchTapePrintedGuard

/-! A concrete attempted row consists of one normalized physical matrix,
its scalar/cart table, and one stored coin packet. The optimizer, scan
and entire random clock are run, not accepted as input functions. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 230000
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact PrivateGrid Adaptive Adaptive.ExactLP Clock.ExactClock
variable {X I E L ι:Type} {m M N A l t T:ℕ} {n:E→ℕ}

variable [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
theorem ClockCart.attempt_reads (p:ClockCart X I m) (hm:0<M) (B:Tables X I L E N m n) (C:p.Topology B M)
    (P:System ι m) (order:List ι) (cover:∀i,i∈order) (b:ℕ) (box:P.box) (hb:P.bits b)
    (rows:List RawLine) (W:linesView rows=namedView P order)
    (A:ℕ) (boundA:A=cutBound N (Fintype.card X))
    (sh:SupplySheet X E (outer m A) M N l T t) (u:Fin (outer m A)→Kit.Script X M N T)
    (clock1:∀j i a z d x,value (sh.clockWord p.eq (j,i,some a,z,d,x)).1=(((u j) i).1 a z d x).val)
    (clock2:∀j i z d x,value (sh.clockWord p.eq (j,i,none,z,d,x)).1=(((u j) i).2 z d x).val):
    mapGuard (ActiveRecord.view (fun s:TapeStage X M=>s.mean hm p.eq (p.tag M))) (p.attempt hm b A rows sh).1=
      RandomClock.ordinalEngine (decision P order b) (oracle P order b) B.coor B.vertices (B.kit M) p.root hm T
        (cast (congrArg (fun a:ℕ=>Fin (outer m a)→Kit.Script X M N T) boundA) u) :=by
  subst A
  unfold ClockCart.attempt RandomClock.ordinalEngine
  apply printedWordGate_view P order rows b _ W cover box hb _ _ _ _ _ u _ _ id
  · intro v ok j
    exact p.play_read v (B.kit M v.point) (C.rows v ok) hm ok sh j (u j) (clock1 j) (clock2 j)
  intro v ok s
  have H:=C.rows v ok
  have len:p.xs.length=Fintype.card X:=C.listed ▸ H.card
  have S:=wordInspect_read s.tree hm p.eq (p.tag M) H.eq p.baseAt p.extraAt B.coor v ok p.xs len
    H.baseAt H.extraAt
  exact S.trans (by rw [C.listed];rfl)

#print axioms ClockCart.attempt_reads
end KiwiLean.R412.BitWork
