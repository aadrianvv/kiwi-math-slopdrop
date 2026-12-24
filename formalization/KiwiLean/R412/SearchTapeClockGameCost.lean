import KiwiLean.R412.SearchTapeClockRates

/-! No caller supplies the metric-width invariant. The original common
denominator for the exact reached physical trajectory controls each
normalized page even though the next one is constructed nonlinearly. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 230000
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact PrivateGrid Adaptive
variable {X I E:Type} [Fintype X] [DecidableEq X] {m N M R l T t b:ℕ}

def playFee (n r q M N m T s b w k cm:ℕ):=
  let wm:=Kit.metricBits n M N m q b;let W:=liveWidth n s w k wm;let K:=liveFee m n M N s w k cm
  2+(N+1)*(stageFee n r M N T W K wm+4)

theorem ClockCart.play_fee (p:ClockCart X I m) (v:TapeRow m) (Q:Kit X I M N m) (H:p.Reads v Q)
    (Qb:Q.InputBits b) (hm:0<M) (ok:v.ok) (s w k cm:ℕ) (P:p.RawRates v N M w k) (B:Coeffs v s)
    (sh:SupplySheet X E R M N l T t) (co:∀a,(sh.clockWord p.eq a).1.length≤M+5 ∧ (sh.clockWord p.eq a).2≤cm)
    (j:Fin R) (d:Fin (N+1)→Kit.Deal X M T)
    (U:∀i a z e x,value (sh.clockWord p.eq (j,i,some a,z,e,x)).1=((d i).1 a z e x).val)
    (V:∀i z e x,value (sh.clockWord p.eq (j,i,none,z,e,x)).1=((d i).2 z e x).val) :
    (p.play hm sh v j).2≤playFee p.xs.length p.names.length Q.labels.labels.card M N m T s b w k cm :=by
  let n:=p.xs.length;let r:=p.names.length
  have nc:n=Fintype.card X:=(congrArg List.length H.xs).trans H.card
  let wm:=Kit.metricBits n M N m Q.labels.labels.card b
  let W:=liveWidth n s w k wm;let K:=liveFee m n M N s w k cm
  let make:=p.slide hm sh v j
  let rate:=stageFee n r M N T W K wm
  apply forwardCells_work (fun z h i=>(make z h i).execute hm z h) (TapeStage.init p.root) (N+1) rate id
  intro h hn u z live i
  have hn':h≤N:=Nat.le_of_lt_succ hn
  have dim:z.Dim n h:=clockHistory_dim hm p.root make n (fun _ _ _=>rfl) h u z live
  have Z:=clockHistory_canonical hm p.root make h u z live
  have fPrev (j':ℕ) (hj:j'<h) (seq:Fin j'→Fin (N+1)) (z':TapeStage X M) (live':(clockHistory hm p.root make j' seq).1=some (some z'))
      (a:Fin (N+1)): let L:=make z' j' a;L.eq=p.eq ∧ L.tag=p.tag M ∧ L.Fields Q hm z' j' (d a) :=
    ⟨rfl,rfl,H.fields hm sh ok j a z' (clockHistory_canonical hm p.root make j' seq z' live') j'
      (hj.le.trans hn') (d a) (U a) (V a)⟩
  have bits:=clockHistory_bits Q Qb hm p.root p.eq (p.tag M) make d h hn.le u z live fPrev
  have middle:wm=Kit.metricBits (Fintype.card X) M N m Q.labels.labels.card b:=by dsimp only [wm];rw [nc]
  have prior (x y:X):(pageRead p.eq z.costs x y).1.width≤W:=by
    have bw:Short wm (pageRead p.eq z.costs x y).1.read:=middle ▸ bits.1 x y
    exact ((Z.read p.eq x y).2 _ bw.within).trans (by dsimp only [W,liveWidth];omega)
  exact (make z h i).execute_fee Q hm z h hn' (d i) (H.fields hm sh ok j i z Z h hn' _ (U i) (V i))
    W K wm (p.slide_rates v Q H hm ok s w k cm wm P B sh co j i z h hn' dim) dim prior
    (fun c x y=>middle ▸ bits.2 hn' c x y)

#print axioms ClockCart.play_fee
end KiwiLean.R412.BitWork
