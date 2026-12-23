import KiwiLean.R412.SearchTapeClockInputs
import KiwiLean.R412.SearchTapeStageFinish

/-! Explicit bounds on every lookup supplied to the live physical step.
The only raw price inputs are caps on actual printed immutable fields,
the actual board query, the signed LP coordinates and the stored coin
address. In particular there is no supplied path or ancestor oracle. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 230000
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact PrivateGrid Adaptive
variable {X I E:Type} [Fintype X] [DecidableEq X] {m N M R l T t:ℕ}

def flowSum (w k:ℕ) (which:ℕ×ℕ→ℕ):=
  let f:=fun i=>which ((Form.clockFlow i).limits w k)
  f .alpha+f .width+f .small+f .theta+f .cap+f .inner+1
theorem flowSum_le (i:Form.ClockField) (w k:ℕ) (s:ℕ×ℕ→ℕ):
    s ((Form.clockFlow i).limits w k)≤flowSum w k s:=by cases i <;> dsimp only [flowSum] <;> omega
def tagRate (M k:ℕ):=2*M+2+k+3
def clockCenterFee (n M N k:ℕ):=centerFee N (stepBill (N+1) N n M k (tagRate M k))
def clockLinkFee (n M N k:ℕ):=k+(1+N*(clockCenterFee n M N k+k+6))+3*(N+1)+3+k
def clockPathFee (m n M N s k:ℕ):=wholePathBill m n (N+1) (clockLinkFee n M N k) s

structure ClockCart.RawRates (p:ClockCart X I m) (v:TapeRow m) (N M w k:ℕ) : Prop where
  pos:1≤w
  eq:∀x y,(p.eq x y).2≤k
  mass:∀i∈p.names,(p.mass i).1.width≤w ∧ (p.mass i).2≤k
  support:∀i∈p.names,∀x,(p.support i x).2≤k
  ink:∀h≤N,∀j,(p.ink M h j).1.width≤w ∧ (p.ink M h j).2≤k
  base:∀h≤N,∀x y,(p.baseAt h x y).2≤k
  extra:∀h≤N,∀i<h,∀u x y,(p.extraAt h i u x y).2≤k
  blocked:∀h≤N,∀x,(p.blocked v h x).2≤k
  profile:∀h≤N,∀x y,(p.profile v h x y).1.width≤w ∧ (p.profile v h x y).2≤k

omit [Fintype X] in
theorem ClockCart.path_rate (p:ClockCart X I m) (v:TapeRow m) (Q:Kit X I M N m) (H:p.Reads v Q)
    (hm:0<M) (ok:v.ok) (s w k:ℕ) (P:p.RawRates v N M w k) (B:Coeffs v s)
    (stage:TapeStage X M) (h:ℕ) (hn:h≤N) (S:stage.Dim p.xs.length h) (a:Cell X M) (x y:X):
    (p.namedPath hm v stage.tree h a x y).1.width≤pathWidth s p.xs.length ∧
    (p.namedPath hm v stage.tree h a x y).2≤clockPathFee m p.xs.length M N s k :=by
  let n:=p.xs.length;let tag:=p.tag M;let c:=centerAt (seedAt stage.tree p.eq tag)
    (selectAt stage.tree hm p.eq tag) h a stage.tree.root
  have E:∀u v,(tag u v).2≤tagRate M k:=bothKeys_fee _ _ ordinalTest_work P.eq
  have C (i:ℕ):(c i).2≤clockCenterFee n M N k:=by
    have V:=storedCenter_work stage.tree hm p.eq tag n (N+1) N k (tagRate M k) S.2.1
      (S.1 ▸ (hn.trans (Nat.le_succ N))) P.eq E h hn a stage.tree.root i
    exact V.trans (by unfold clockCenterFee centerFee climbTick;gcongr)
  let lim:=clockLinkFee n M N k;let links:=makeLinks p.baseAt p.extraAt c h
  have Z:k≤lim:=by dsimp only [lim,clockLinkFee];omega
  have L (x y:X):(links x y).1.length≤N+1 ∧ (links x y).2≤lim:=by
    constructor
    · simp [links,makeLinks_val];omega
    have V:=makeLinks_work p.baseAt p.extraAt c h k (clockCenterFee n M N k) x y (P.base h hn ..)
      (fun i hi u=>P.extra h hn i hi u x y) (fun i _=>C i)
    exact V.trans ((show k+(1+h*(clockCenterFee n M N k+k+6))+3*(h+1)+3≤
        k+(1+N*(clockCenterFee n M N k+k+6))+3*(N+1)+3 by gcongr).trans (Nat.le_add_right ..))
  have ne:1≤p.xs.length:=List.length_pos_iff.mpr (fun z=>by have A:=H.cover p.root;rw [z] at A;contradiction)
  have V:=pathMeter_work p.eq H.eq links (p.baseAt h) v ok p.xs x y s (N+1) lim B ne L
    (fun x y=>(P.base h hn x y).trans Z) (fun x y=>(P.eq x y).trans Z)
  exact ⟨V.2,V.1⟩

def liveWidth (n s w k wm:ℕ):=w+flowSum w k Prod.fst+pathWidth s n+wm+1
def liveFee (m n M N s w k coins:ℕ):=k+tagRate M k+3+flowSum w k Prod.snd+
  clockPathFee m n M N s k+coins+3

omit [Fintype X] in
theorem ClockCart.slide_rates (p:ClockCart X I m) (v:TapeRow m) (Q:Kit X I M N m) (H:p.Reads v Q)
    (hm:0<M) (ok:v.ok) (s w k cm wm:ℕ) (P:p.RawRates v N M w k) (B:Coeffs v s)
    (sh:SupplySheet X E R M N l T t) (co:∀a,(sh.clockWord p.eq a).1.length≤M+5 ∧ (sh.clockWord p.eq a).2≤cm)
    (j:Fin R) (i:Fin (N+1)) (stage:TapeStage X M) (h:ℕ) (hn:h≤N) (S:stage.Dim p.xs.length h):
    (p.slide hm sh v j stage h i).Limits (liveWidth p.xs.length s w k wm) (liveFee m p.xs.length M N s w k cm) :=by
  let W:=liveWidth p.xs.length s w k wm;let K:=liveFee m p.xs.length M N s w k cm
  have W0:w≤W:=by dsimp only [W,liveWidth];omega
  have K0:k≤K:=by dsimp only [K,liveFee];omega
  have coin:cm≤K:=by dsimp only [K,liveFee];omega
  have E:∀a b,(p.tag M a b).2≤tagRate M k:=bothKeys_fee _ _ ordinalTest_work P.eq
  have tag:tagRate M k+3≤K:=by dsimp only [K,liveFee];omega
  have val (u:PanelSlot):(p.ink M h u).1.valid:=by
    cases u <;>first|exact zeroTape_ok.2.1|exact H.bound.1|exact H.base.1|exact (H.scales h hn).1
  have flow (f:Form.ClockField):(p.flow M h f).1.width≤W ∧ (p.flow M h f).2≤K :=by
    let r:=p.ink M h
    have F (j:PanelSlot):(r j).1.valid ∧ (r j).1.read=(r j).1.read ∧ (r j).1.width≤w ∧ (r j).2≤k:=
      ⟨val j,rfl,P.ink h hn j⟩
    have U:=CellExpr.run_spec (Form.clockFlow f) r (fun j=>(r j).1.read) w k F
    exact ⟨U.2.2.1.trans ((flowSum_le f w k Prod.fst).trans (by dsimp only [W,liveWidth];omega)),
      U.2.2.2.trans ((flowSum_le f w k Prod.snd).trans (by dsimp only [K,liveFee];omega))⟩
  have raw (z:QRead) (A:z.1.width≤w ∧ z.2≤k): z.1.width≤W ∧ z.2≤K:=⟨A.1.trans W0,A.2.trans K0⟩
  have path (a x y):=p.path_rate v Q H hm ok s w k P B stage h hn S a x y
  refine ⟨P.pos.trans W0,fun x y=>(P.eq x y).trans K0,fun a b=>(E a b).trans (by omega),
    fun a b=>(optionalTest_fee _ E a b).trans tag,fun i hi=>raw _ (P.mass i hi),fun i hi x=>(P.support i hi x).trans K0,
    fun x=>(P.blocked h hn x).trans K0,?_,fun x y=>raw _ (P.profile h hn x y), flow .width,flow .small,flow .theta,
    flow .cap,raw _ (P.ink h hn .scale),?_,fun _ _ _ _=>⟨(co _).1,(co _).2.trans coin⟩,
    fun _ _ _=>⟨(co _).1,(co _).2.trans coin⟩⟩
  · intro a x y;exact ⟨(path a x y).1.trans (by dsimp only [W,liveWidth];omega),
      (path a x y).2.trans (by dsimp only [K,liveFee];omega)⟩
  intro a;cases a with | none=>exact flow .width | some _=>exact flow .inner

#print axioms ClockCart.path_rate
#print axioms ClockCart.slide_rates
end KiwiLean.R412.BitWork
