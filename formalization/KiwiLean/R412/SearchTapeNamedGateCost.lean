import KiwiLean.R412.SearchTapeSurvivingOutput
import KiwiLean.R412.SearchTapeCapsData
/-! Transmit a measured adaptive LP bound from occurrence numbering to
the original printed constraints, including all retained signed rows.
Only list presentation and row feasibility are changed. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 240000
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact PrivateGrid Adaptive Adaptive.ExactLP
variable {X I E L ι:Type} [Fintype X] [DecidableEq X] {m M N l t T:ℕ} {n:E→ℕ}
theorem ClockCart.named_limits (p:ClockCart X I m) (hm:0<M) (B:Tables X I L E N m n)
    (top:p.Topology B M) (P:System ι m) (order:List ι) (cover:∀i,i∈order)
    (b A K:ℕ) (rows:List RawLine) (actual:linesView rows=namedView P order)
    (box:P.box) (hb:P.bits b) (hM:0<m) (A0:0<A) (cut:A=cutBound N (Fintype.card X))
    (cap rwid:ℕ) (pos:1≤rwid) (fits:∀v∈rows,v.cells.length≤cap ∧ v.Fits rwid)
    (power:∀m r p a s,minBill m r p a s≤(m+r+p+a+s+2)^K)
    (sh:SupplySheet X E (outer m A) M N l T t) (u:Fin (outer m A)→Kit.Script X M N T)
    (U:∀j i z slot ek x,value (sh.clockWord p.eq (j,i,some z,slot,ek,x)).1=(((u j) i).1 z slot ek x).val)
    (V:∀j i slot ek x,value (sh.clockWord p.eq (j,i,none,slot,ek,x)).1=(((u j) i).2 slot ek x).val)
    (w k:ℕ) (rates:∀v:TapeRow m,v.ok→Coeffs v (solutionBits m rows.length b A+1)→p.RawRates v N M w k):
    (p.attempt hm b A rows sh).2≤pageGameBill p.xs.length p.names.length m rows.length cap rwid b A M N T sh.clock.length K w k ∧
    ∀q,(p.attempt hm b A rows sh).1=some (some q)→q.1.ok ∧ P.feasible q.1.point ∧
      Coeffs q.1 (solutionBits m rows.length b A+1) ∧ ProducedBy (fun v j=>p.play hm sh v j) q:=by
  obtain ⟨eqv,tab⟩:=physical_names P order rows actual
  let Q:=occSystem P order eqv;have region:=occ_region P order eqv cover
  have bx:Q.box:=fun y good=>box y ((region.point y).mpr good)
  have bd:Q.bits b:=fun j=>hb _
  have Z:=p.attempt_limits hm B top b A K rows Q tab bx bd hM A0 cut cap rwid pos fits power sh u U V w k
    (fun v ok _ short=>rates v ok short)
  refine ⟨Z.1,?_⟩
  intro q hq; obtain ⟨ok,feas,width,tr⟩:=Z.2 q hq
  exact ⟨ok,(region.point q.1.point).mpr feas,width,tr⟩

theorem ClockCart.kept_rates {A:ℕ} (p:ClockCart X I m) (hm:0<M) (v:TapeRow m) (Q:Kit X I M N m)
    (H:p.Reads v Q) (ok:v.ok) (s r:ℕ) (sz:Coeffs v s) (R:p.RawRates v N M r r)
    (sh:SupplySheet X E (outer m A) M N l T t) (u:Fin (outer m A)→Kit.Script X M N T)
    (U:∀j i z slot ek x,value (sh.clockWord p.eq (j,i,some z,slot,ek,x)).1=(((u j) i).1 z slot ek x).val)
    (V:∀j i slot ek x,value (sh.clockWord p.eq (j,i,none,slot,ek,x)).1=(((u j) i).2 slot ek x).val)
    (st:TapeStage X M) (live:ProducedBy (fun y j=>p.play hm sh y j) (v,some st)):
    st.Canonical ∧ ∀x y,(⟨Kit.metricBits p.xs.length M N m p.names.length (r+s+1)+1,
      oldLookup p.xs.length r⟩:QueryCap).Holds (pageRead p.eq st.costs x y):=by
  classical
  have B:=p.inputBits_of_rates v Q H r r s R sz
  have T:=p.kept_costs hm v Q H ok B sh u U V st live r R.eq
  have names:p.names.toFinset=Q.labels.labels:=by ext i;simpa only [List.mem_toFinset] using H.names i
  have num:Q.labels.labels.card=p.names.length:=(congrArg Finset.card names).symm.trans (List.toFinset_card_of_nodup H.nameOnce)
  refine ⟨T.2.1,?_⟩
  intro x y
  have z:=T.2.2 x y;rw [num] at z
  exact ⟨(T.2.1.read p.eq x y).1,z⟩
#print axioms ClockCart.named_limits
#print axioms ClockCart.kept_rates
end KiwiLean.R412.BitWork
