import KiwiLean.R412.SearchTapeClockGameCost
import KiwiLean.R412.SearchTapeInspectorWork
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

def ClockCart.inspect (p:ClockCart X I m) (hm:0<M) (v:TapeRow m) (s:TapeStage X M) (N:ℕ) :=
  wordInspect s.tree hm p.eq (p.tag M) p.baseAt p.extraAt v p.xs N

def ClockCart.attempt (p:ClockCart X I m) (hm:0<M) (b A:ℕ) (rows:List RawLine)
    (sh:SupplySheet X E (outer m A) M N l T t):=
  printedWordGate m b A rows (fun v s=>p.inspect hm v s N) (fun v j=>p.play hm sh v j) id

variable [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
structure ClockCart.Topology (p:ClockCart X I m) (B:Tables X I L E N m n) (M:ℕ):Prop where
  rows:∀v:TapeRow m,v.ok→p.Reads v (B.kit M v.point)
  listed:p.xs=B.vertices

theorem ClockCart.attempt_reads (p:ClockCart X I m) (hm:0<M) (B:Tables X I L E N m n) (C:p.Topology B M)
    (P:System ι m) (order:List ι) (cover:∀i,i∈order) (b:ℕ) (box:P.box) (hb:P.bits b)
    (rows:List RawLine) (W:linesView rows=namedView P order)
    (A:ℕ) (boundA:A=cutBound N (Fintype.card X))
    (sh:SupplySheet X E (outer m A) M N l T t) (u:Fin (outer m A)→Kit.Script X M N T)
    (clock1:∀j i a z d x,value (sh.clockWord p.eq (j,i,some a,z,d,x)).1=(((u j) i).1 a z d x).val)
    (clock2:∀j i z d x,value (sh.clockWord p.eq (j,i,none,z,d,x)).1=(((u j) i).2 z d x).val):
    mapGuard (ActiveRecord.view (fun s:TapeStage X M=>s.mean hm p.eq (p.tag M))) (p.attempt hm b A rows sh).1=
      RandomClock.ordinalEngine (decision P order b) (oracle P order b) B.coor B.vertices (B.kit M) p.root hm T
        (boundA ▸ u) :=by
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

/-- Extract the semantic common-width input from the actual written
primitive fields. No external bit-size certificate about the realized
clock trajectory is needed. -/
theorem ClockCart.inputBits_of_rates (p:ClockCart X I m) (y:TapeRow m) (Q:Kit X I M N m)
    (R:p.Reads y Q) (w k s:ℕ) (W:p.RawRates y N M w k) (B:Coeffs y s):
    Q.InputBits (w+s+1):=by
  have rc {v:QRead} {z:ℚ} (h:GoodRead v z) (vW:v.1.width≤w):Short (w+s+1) z:=
    h.2 ▸ (raw_short _ vW).mono (by omega)
  refine ⟨?_,?_,rc R.base (W.ink 0 (Nat.zero_le _) .K).1,rc R.bound (W.ink 0 (Nat.zero_le _) .b).1,
    fun j hj=>rc (R.scales j hj) (W.ink j hj .scale).1,?_,?_⟩
  · rw [←R.xs];exact R.cover
  · intro i;rw [←R.vals];exact (B i).mono (by omega)
  · intro j hj x z;exact rc (R.profile j hj x z) (W.profile j hj x z).1
  intro i hi;have e: i∈p.names:=(R.names i).mpr hi;exact rc (R.mass i e) (W.mass i e).1

#print axioms ClockCart.attempt_reads
#print axioms ClockCart.inputBits_of_rates
end KiwiLean.R412.BitWork
