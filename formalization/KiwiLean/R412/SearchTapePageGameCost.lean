import KiwiLean.R412.SearchTapePageGame
import KiwiLean.R412.SearchTapeRateInput
import KiwiLean.R412.SearchTapeInspectorWork
import KiwiLean.R412.SearchTapeClockGameCost
import KiwiLean.R412.SearchTapeAdaptiveFees
import KiwiLean.R412.SearchTapeGateWitness

/-! The dynamic LP+clock bill is obtained from the printed rows themselves.
The signed separating rows are neither supplied nor presumed to be short;
the bound is recovered from the original scan on the actual stored tower. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 230000
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact PrivateGrid Adaptive Adaptive.ExactLP Clock.ExactClock
variable {X I E L ι:Type} [Fintype X] [DecidableEq X] {m M N l t T:ℕ} {n:E→ℕ}

def clockReadFee (rows R M N T k:ℕ):=(1+rows*(clockCompare R M N T k+3))+(2+3*(M+5))+3
theorem popField_len (w:ℕ) (u:Word): (popField w u).1.1.length≤w:=by
  induction w generalizing u with
  | zero=>rfl
  | succ w ih=>cases u with
    | nil=>simp [popField]
    | cons b r=>exact Nat.succ_le_succ (ih r)

omit [Fintype X] [DecidableEq X] in
theorem SupplySheet.clock_cap {R:ℕ} (sh:SupplySheet X E R M N l T t) (eq:X→X→Bool×ℕ) (k:ℕ)
    (bounds:∀x y,(eq x y).2≤k) (a:ClockAddr X R M N T):
    (sh.clockWord eq a).1.length≤M+5 ∧ (sh.clockWord eq a).2≤clockReadFee sh.clock.length R M N T k:=by
  have H:=sheetWords_fee sh eq (fun _ _=>(false,0)) k 0 0 bounds (fun _ _=>le_rfl)
  exact ⟨popField_len _ _,H.1 a⟩

omit [Fintype X] [DecidableEq X] in
theorem ClockCart.seen (p:ClockCart X I m) (hm:0<M) {A:ℕ} (sh:SupplySheet X E (outer m A) M N l T t)
    (v:TapeRow m) (j:Fin (outer m A)) (s:TapeStage X M) (H:(p.play hm sh v j).1=some (some s)):
    s.Dim p.xs.length (N+1):=
  clockHistory_dim hm p.root (p.slide hm sh v j) _ (fun _ _ _=>rfl) (N+1) id s H

def pageGameBill (xs names m r cap raww b A M N T words K w k:ℕ):=
  let s:=solutionBits m r b A+1
  let kr:=playFee xs names names M N m T s (w+s+1) w k (clockReadFee words (outer m A) M N T k)
  let ki:=inspectorRate m xs M N (N+1) s (k+tagRate M k)
  admitBill m r cap raww+gateFee m r r b A K kr ki+3

theorem ClockCart.attempt_limits (p:ClockCart X I m) (hm:0<M) (B:Tables X I L E N m n) (C:p.Topology B M)
    (b A K:ℕ) (rows:List RawLine) (P:System (Fin rows.length) m) (table:HoldsLineDeck rows P)
    (box:P.box) (hb:P.bits b) (hM:0<m) (A0:0<A) (cut:A=cutBound N (Fintype.card X))
    (cap rwid:ℕ) (pos:1≤rwid) (fits:∀v∈rows,v.cells.length≤cap ∧ v.Fits rwid)
    (power:∀m r p a s,minBill m r p a s≤(m+r+p+a+s+2)^K)
    (sh:SupplySheet X E (outer m A) M N l T t) (coins:Fin (outer m A)→Kit.Script X M N T)
    (clock1:∀j i a z d x,value (sh.clockWord p.eq (j,i,some a,z,d,x)).1=(((coins j) i).1 a z d x).val)
    (clock2:∀j i z d x,value (sh.clockWord p.eq (j,i,none,z,d,x)).1=(((coins j) i).2 z d x).val)
    (w k:ℕ) (rates:∀v:TapeRow m,v.ok→P.feasible v.point→Coeffs v (solutionBits m rows.length b A+1)→p.RawRates v N M w k):
    (p.attempt hm b A rows sh).2≤pageGameBill p.xs.length p.names.length m rows.length cap rwid b A M N T sh.clock.length K w k ∧
    ∀q,(p.attempt hm b A rows sh).1=some (some q)→q.1.ok ∧ P.feasible q.1.point ∧
      Coeffs q.1 (solutionBits m rows.length b A+1) ∧ ProducedBy (fun v j=>p.play hm sh v j) q:=by
  let a:=admitRows m rows;let r:=rows.length
  have names:a.1.map Prod.fst=List.finRange r:=admitRows_names rows
  have len:a.1.length=r:=by simpa only [List.length_map,List.length_finRange] using congrArg List.length names
  obtain ⟨base,ok⟩:=admitRows_present rows P table
  let s:=solutionBits m r b A+1
  let cm:=clockReadFee sh.clock.length (outer m A) M N T k;let rr:=p.names.length
  let kr:=playFee p.xs.length rr rr M N m T s (w+s+1) w k cm
  let k':=k+tagRate M k;let ki:=inspectorRate m p.xs.length M N (N+1) s k'
  have step (v:TapeRow m) (okv:v.ok) (fv:P.feasible v.point) (sz:Coeffs v s) (j:Fin (outer m A)):
      (p.play hm sh v j).2≤kr ∧ ∀ z,(p.play hm sh v j).1=some (some z)→
        (p.inspect hm v z N).2≤ki ∧ ∀d∈(p.inspect hm v z N).1,d.ok ∧ Coeffs d A:=by
    let Q:=B.kit M v.point;have V:=C.rows v okv;have Y:=rates v okv fv sz
    have common:=p.inputBits_of_rates v Q V w k s Y sz
    let hx:=(B.kit M v.point).labels.labels
    classical
    have labels:p.names.toFinset=hx:=by ext i;simpa only [List.mem_toFinset] using V.names i
    have count:Q.labels.labels.card=rr:=(congrArg Finset.card labels).symm.trans (List.toFinset_card_of_nodup V.nameOnce)
    have cq:=p.play_fee v Q V common hm okv s w k cm Y sz sh (sh.clock_cap p.eq k Y.eq)
      j (coins j) (clock1 j) (clock2 j)
    rw [count] at cq;refine ⟨cq,?_⟩
    intro z done
    have dim:=p.seen hm sh v j z done
    have xall:p.xs.length=Fintype.card X:=(congrArg List.length V.xs).trans V.card
    have nonzero:1≤p.xs.length:=List.length_pos_iff.mpr (by intro emp;have h:=V.cover p.root;rw [emp] at h;contradiction)
    have tk:∀u v,(p.tag M u v).2≤tagRate M k:=bothKeys_fee _ _ ordinalTest_work Y.eq
    have cost:=wordInspect_fee z.tree hm p.eq (p.tag M) V.eq p.baseAt p.extraAt v okv p.xs nonzero N (N+1) s k'
      dim.2.1 dim.1.le sz (fun x y=>(Y.eq x y).trans (Nat.le_add_right ..))
      (fun a z=>(tk a z).trans (Nat.le_add_left ..)) (fun h hn x y=>(Y.base h hn x y).trans (Nat.le_add_right ..))
      (fun h hn i hi z x y=>(Y.extra h hn i hi z x y).trans (Nat.le_add_right ..))
    refine ⟨cost,?_⟩
    intro d hd; rw [cut]
    exact wordInspect_short z.tree hm p.eq (p.tag M) V.eq p.baseAt p.extraAt B.coor v okv p.xs V.cover xall V.baseAt V.extraAt d
      (Option.mem_def.mp hd)
  have pay:=wordGate_end P a.1 ok base (fun i=>names ▸ List.mem_finRange i) box hb hM A0 K power
    (fun v z=>p.inspect hm v z N) (fun v j=>p.play hm sh v j) kr ki step id
  have Kpay:=pay.1
  rw [len] at Kpay
  refine ⟨Nat.add_le_add_right (Nat.add_le_add (admitRows_fee rows cap rwid pos fits) Kpay) 3,?_⟩
  intro q hq
  obtain ⟨qo,feas,short⟩:=pay.2 q hq
  exact ⟨qo,feas,short,wordGate_produced a.1 b A (fun v z=>p.inspect hm v z N)
    (fun v j=>p.play hm sh v j) id q hq⟩

theorem ClockCart.attempt_fee (p:ClockCart X I m) (hm:0<M) (B:Tables X I L E N m n) (C:p.Topology B M)
    (b A K:ℕ) (rows:List RawLine) (P:System (Fin rows.length) m) (table:HoldsLineDeck rows P)
    (box:P.box) (hb:P.bits b) (hM:0<m) (A0:0<A) (cut:A=cutBound N (Fintype.card X))
    (cap rwid:ℕ) (pos:1≤rwid) (fits:∀v∈rows,v.cells.length≤cap ∧ v.Fits rwid)
    (power:∀m r p a s,minBill m r p a s≤(m+r+p+a+s+2)^K)
    (sh:SupplySheet X E (outer m A) M N l T t) (coins:Fin (outer m A)→Kit.Script X M N T)
    (clock1:∀j i a z d x,value (sh.clockWord p.eq (j,i,some a,z,d,x)).1=(((coins j) i).1 a z d x).val)
    (clock2:∀j i z d x,value (sh.clockWord p.eq (j,i,none,z,d,x)).1=(((coins j) i).2 z d x).val)
    (w k:ℕ) (rates:∀v:TapeRow m,v.ok→P.feasible v.point→Coeffs v (solutionBits m rows.length b A+1)→p.RawRates v N M w k):
    (p.attempt hm b A rows sh).2≤pageGameBill p.xs.length p.names.length m rows.length cap rwid b A M N T sh.clock.length K w k :=
  (p.attempt_limits hm B C b A K rows P table box hb hM A0 cut cap rwid pos fits power sh coins clock1 clock2 w k rates).1

#print axioms ClockCart.attempt_limits
#print axioms ClockCart.attempt_fee
end KiwiLean.R412.BitWork
