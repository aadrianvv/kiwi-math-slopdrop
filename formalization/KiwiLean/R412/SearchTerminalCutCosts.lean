import KiwiLean.R412.SearchTerminalCuts
import KiwiLean.R412.SearchFractionView
import KiwiLean.R412.SearchTapePackBound

/-! Uniform literal word-cost staging for all cut balance operations. The
number of rational arithmetic layers is fixed; only the real edge and
leaf scans vary with the printed name, including malformed guesses. -/
set_option autoImplicit false
set_option maxHeartbeats 180000
namespace KiwiLean.R412.BitWork
open Adaptive
open scoped Classical

def PaidBound (w k : ℕ) (p : Fraction×ℕ) : Prop := p.1.width≤w ∧ p.2≤k

def growW (w : ℕ) := 3*w+2
def growK (w k : ℕ) := 2*k+terminalCompareBill w+5

theorem bound_weaken {p : Fraction×ℕ} {w k w' k' : ℕ}
    (h : PaidBound w k p) (a : w≤w') (b : k≤k') : PaidBound w' k' p :=
  ⟨h.1.trans a,h.2.trans b⟩

theorem bound_step {p : Fraction×ℕ} {w k : ℕ} (h : PaidBound w k p) :
    PaidBound (growW w) (growK w k) p := by
  apply bound_weaken h
  · unfold growW;omega
  · unfold growK terminalCompareBill;omega

theorem bound_add {p q : Fraction×ℕ} {w k : ℕ} (hp : PaidBound w k p) (hq : PaidBound w k q) :
    PaidBound (growW w) (growK w k) (addPaid p q) := by
  refine ⟨raw_sum_width hp.1 hq.1,?_⟩
  have C := addQ_work p.1 q.1 hp.1 hq.1
  have P:=hp.2;have Q:=hq.2
  change p.2+q.2+(addQ p.1 q.1).2+3≤_
  unfold growK terminalCompareBill;omega

theorem bound_sub {p q : Fraction×ℕ} {w k : ℕ} (hp : PaidBound w k p) (hq : PaidBound w k q) :
    PaidBound (growW w) (growK w k) (subPaid p q) := by
  have hq' : (flipQ q.1).width≤w := hq.1
  refine ⟨raw_sum_width hp.1 hq',?_⟩
  have C := addQ_work p.1 (flipQ q.1) hp.1 hq'
  have P:=hp.2;have Q:=hq.2
  change p.2+q.2+(addQ p.1 (flipQ q.1)).2+4≤_
  unfold growK terminalCompareBill;omega

theorem bound_times {p q : Fraction×ℕ} {w k : ℕ} (hp : PaidBound w k p) (hq : PaidBound w k q) :
    PaidBound (growW w) (growK w k) (timesPaid p q) := by
  refine ⟨(raw_prod_width hp.1 hq.1).trans (by unfold growW;omega),?_⟩
  have C := mulQ_work p.1 q.1 hp.1 hq.1
  have P:=hp.2;have Q:=hq.2
  change p.2+q.2+(mulQ p.1 q.1).2+3≤_
  unfold growK terminalCompareBill;omega

theorem bound_max {p q : Fraction×ℕ} {w k : ℕ} (hp : PaidBound w k p) (hq : PaidBound w k q) :
    PaidBound (growW w) (growK w k) (maximumPaid p q) := by
  have R : (maxTape p.1 q.1).1.width≤w := by unfold maxTape;dsimp only;split <;> first | exact hp.1 | exact hq.1
  refine ⟨R.trans (by unfold growW;omega),?_⟩
  have C := leQ_work p.1 q.1 hp.1 hq.1
  have P:=hp.2;have Q:=hq.2
  change p.2+q.2+(leQ p.1 q.1).2+2+3≤_
  unfold growK terminalCompareBill;omega

/-- Fixed-depth staging, so the resulting bounds are polynomials, not
exponential in a variable number of arithmetic operations. -/
def stageW (w : ℕ) (i : ℕ) : ℕ := Nat.iterate growW i w
def stageK (w k : ℕ) : ℕ→ℕ
  | 0 => k
  | i+1 => growK (stageW w i) (stageK w k i)

theorem stageW_succ (w i : ℕ) : stageW w (i+1)=growW (stageW w i) := by simp [stageW,Function.iterate_succ_apply']

def StageBound (w k i : ℕ) (p : Fraction×ℕ) := PaidBound (stageW w i) (stageK w k i) p

theorem bound_promote {p : Fraction×ℕ} {w k i : ℕ} (h : StageBound w k i p) : StageBound w k (i+1) p := by
  unfold StageBound;rw [stageW_succ];exact bound_step h

theorem stage_add {p q : Fraction×ℕ} {w k i : ℕ} (hp : StageBound w k i p) (hq : StageBound w k i q) : StageBound w k (i+1) (addPaid p q) := by
  unfold StageBound;rw [stageW_succ];exact bound_add hp hq

theorem stage_sub {p q : Fraction×ℕ} {w k i : ℕ} (hp : StageBound w k i p) (hq : StageBound w k i q) : StageBound w k (i+1) (subPaid p q) := by
  unfold StageBound;rw [stageW_succ];exact bound_sub hp hq

theorem stage_times {p q : Fraction×ℕ} {w k i : ℕ} (hp : StageBound w k i p) (hq : StageBound w k i q) : StageBound w k (i+1) (timesPaid p q) := by
  unfold StageBound;rw [stageW_succ];exact bound_times hp hq

theorem stage_max {p q : Fraction×ℕ} {w k i : ℕ} (hp : StageBound w k i p) (hq : StageBound w k i q) : StageBound w k (i+1) (maximumPaid p q) := by
  unfold StageBound;rw [stageW_succ];exact bound_max hp hq

namespace CutTape
variable {f v j : ℕ} (Q : CutTape v f j)

def baseW (f s : ℕ) := pathWidth s f+3
def baseK (f s K : ℕ) := crowdedSumBill f s K (2*K+2)+3

theorem base_distance (s K : ℕ) (hc : ∀e,CertifiedTape (Q.cost e).1)
    (hs : ∀ e,Short s (Q.cost e).1.read) (cc : ∀ e,(Q.cost e).2≤K)
    (cs : ∀ e x,(Q.side e x).2≤K) (x y : Fin v) : StageBound (baseW f s) (baseK f s K) 0 (Q.distance x y) := by
  have C (e : Fin f) : (Q.sep x y e).2≤2*K+2 := by
    change (Q.side e x).2+(Q.side e y).2+2≤_
    have h₁:=cs e x;have h₂:=cs e y;omega
  have H:=crowdedSum_work Q.cost (Q.sep x y) s K (2*K+2) hc hs cc C
  exact ⟨H.1.trans (by simp only [stageW,Function.iterate_zero, id_eq,baseW];omega),H.2.trans (by simp only [stageK,baseK];omega)⟩

variable (s K : ℕ) (hc : ∀e,CertifiedTape (Q.cost e).1) (hs : ∀ e,Short s (Q.cost e).1.read)
    (cc : ∀ e,(Q.cost e).2≤K) (cs : ∀ e x,(Q.side e x).2≤K)
    (z : Fin f→Fraction×ℕ) (hz : ∀e,CertifiedTape (z e).1) (hshort : ∀ e,Short s (z e).1.read)
    (cz : ∀ e,(z e).2≤K)

private theorem constTwo : StageBound (baseW f s) (baseK f s K) 0 (bitsOf 2,1) := by
  have H : Within 3 2 := by norm_num [Within]
  refine ⟨(bitsOf_width H).trans (by simp only [stageW,Function.iterate_zero, id_eq,baseW];omega),?_⟩
  change 1≤baseK f s K;unfold baseK;omega
private theorem constHalf : StageBound (baseW f s) (baseK f s K) 0 (bitsOf (1/2),1) := by
  have H : Within 3 (1/2) := by norm_num [Within]
  refine ⟨(bitsOf_width H).trans (by simp only [stageW,Function.iterate_zero, id_eq,baseW];omega),?_⟩
  change 1≤baseK f s K;unfold baseK;omega

include hc hs cc cs hz hshort cz in
theorem radius_cost (i : Fin j) : StageBound (baseW f s) (baseK f s K) 2 (Q.radius z i) := by
  have base:=Q.base_distance s K hc hs cc cs Q.root (Q.leaf i)
  have C (e : Fin f) : (Q.side e (Q.leaf i)).2≤2*K+2 := (cs e _).trans (by omega)
  have P:=crowdedSum_work z (fun e=>Q.side e (Q.leaf i)) s K (2*K+2) hz hshort cz C
  have H : StageBound (baseW f s) (baseK f s K) 0 (crowdedSum z (fun e=>Q.side e (Q.leaf i))) :=
    ⟨P.1.trans (by simp only [stageW,Function.iterate_zero, id_eq,baseW];omega),P.2.trans (by simp only [stageK,baseK];omega)⟩
  exact stage_sub (bound_promote base) (stage_times (constTwo (f:=f) s K) H)

include hc hs cc cs hz hshort cz in
theorem pair_cost (i k : Fin j) : StageBound (baseW f s) (baseK f s K) 4 (Q.pair z i k) := by
  have base:=Q.base_distance s K hc hs cc cs (Q.leaf i) (Q.leaf k)
  have a:=Q.radius_cost s K hc hs cc cs z hz hshort cz i
  have b:=Q.radius_cost s K hc hs cc cs z hz hshort cz k
  exact stage_sub (stage_sub (bound_promote (bound_promote base)) a) (bound_promote b)

include hc hs cc cs hz hshort cz in
theorem point_cost (x : Fin v) : StageBound (baseW f s) (baseK f s K) 7 (Q.point z x) := by
  have A:=Q.pair_cost s K hc hs cc cs z hz hshort cz Q.aa Q.bb
  have h:=constHalf (f:=f) s K
  have P:=stage_times A (bound_promote (bound_promote (bound_promote (bound_promote h))))
  have da:=Q.base_distance s K hc hs cc cs x (Q.leaf Q.aa)
  have db:=Q.base_distance s K hc hs cc cs x (Q.leaf Q.bb)
  have ra:=Q.radius_cost s K hc hs cc cs z hz hshort cz Q.aa
  have rb:=Q.radius_cost s K hc hs cc cs z hz hshort cz Q.bb
  have l:=stage_sub (bound_promote (bound_promote da)) ra
  have r:=stage_sub (bound_promote (bound_promote db)) rb
  exact stage_max (stage_sub (bound_promote (bound_promote l)) P) (stage_sub (bound_promote (bound_promote r)) P)


def ownsBill (f j s K : ℕ) :=
  let W₄:=stageW (baseW f s) 4
  let K₄:=stageK (baseW f s) (baseK f s K) 4
  let W₈:=max (stageW (baseW f s) 8) (s+1)
  let K₈:=stageK (baseW f s) (baseK f s K) 8
  (1+j*((1+j*(2*K₄+terminalCompareBill W₄+6))+3))+
    (K₈+K+2*terminalCompareBill W₈+4)+3

include hc hs cc cs hz hshort cz in
theorem owns_cost : (Q.owns z).2≤ownsBill f j s K := by
  let W₄:=stageW (baseW f s) 4
  let K₄:=stageK (baseW f s) (baseK f s K) 4
  let W₈:=max (stageW (baseW f s) 8) (s+1)
  let K₈:=stageK (baseW f s) (baseK f s K) 8
  let a:=Q.pair z Q.aa Q.bb
  let P (i k : Fin j) := let b:=Q.pair z i k;let c:=leQ b.1 a.1;(c.1,b.2+a.2+c.2+3)
  have ab := Q.pair_cost s K hc hs cc cs z hz hshort cz Q.aa Q.bb
  have pBudget (i k : Fin j): (P i k).2≤2*K₄+terminalCompareBill W₄+3 := by
    have B:=Q.pair_cost s K hc hs cc cs z hz hshort cz i k
    have A₁ : a.1.width≤W₄:=ab.1
    have A₂ : a.2≤K₄:=ab.2
    have B₁ : (Q.pair z i k).1.width≤W₄:=B.1
    have B₂ : (Q.pair z i k).2≤K₄:=B.2
    have C := leQ_work (Q.pair z i k).1 a.1 B₁ A₁
    change (Q.pair z i k).2+a.2+(leQ (Q.pair z i k).1 a.1).2+3≤_
    unfold terminalCompareBill;omega
  let row (i : Fin j):=everyQ (P i) (List.finRange j)
  have rows (i : Fin j) : (row i).2≤1+j*(2*K₄+terminalCompareBill W₄+6) := by
    have H := (finiteQ_charge _ (List.finRange j) (2*K₄+terminalCompareBill W₄+3) (fun k _=>pBudget i k)).1
    simpa only [row,List.length_finRange,show 2*K₄+terminalCompareBill W₄+3+3=2*K₄+terminalCompareBill W₄+6 by omega] using H
  have H := (finiteQ_charge row (List.finRange j) (1+j*(2*K₄+terminalCompareBill W₄+6)) (fun i _=>rows i)).1
  rw [List.length_finRange] at H
  let m:=addPaid (Q.point z (Q.u Q.focus)) (Q.point z (Q.vtx Q.focus))
  have mh:=stage_add (Q.point_cost s K hc hs cc cs z hz hshort cz (Q.u Q.focus)) (Q.point_cost s K hc hs cc cs z hz hshort cz (Q.vtx Q.focus))
  have mw : m.1.width≤W₈ := mh.1.trans (le_max_left ..)
  have mc : m.2≤K₈:=mh.2
  have cw : (Q.cost Q.focus).1.width≤W₈ := (hc Q.focus).2 _ ((hs Q.focus).within) |>.trans (le_max_right ..)
  have h₁:=leQ_work m.1 (Q.cost Q.focus).1 mw cw
  have h₂:=leQ_work (Q.cost Q.focus).1 m.1 cw mw
  have cf:=cc Q.focus
  change (everyQ row (List.finRange j)).2 + (equalPaid m (Q.cost Q.focus)).2 +3≤_
  change _ ≤ (1+j*((1+j*(2*K₄+terminalCompareBill W₄+6))+3))+(K₈+K+2*terminalCompareBill W₈+4)+3
  change (leQ m.1 (Q.cost Q.focus).1).2≤terminalCompareBill W₈ at h₁
  change (leQ (Q.cost Q.focus).1 m.1).2≤terminalCompareBill W₈ at h₂
  change (everyQ row (List.finRange j)).2 + (m.2+(Q.cost Q.focus).2+(leQ m.1 (Q.cost Q.focus).1).2+(leQ (Q.cost Q.focus).1 m.1).2+4)+3 ≤ _
  omega

/-- Bit cost of the literal (possibly negative) floor-division coordinate.
The width of `r` is charged, including the total rational zero-inversion
branch, rather than assuming a favorable guessed radius. -/
def slotBill (f s K W L : ℕ) :=
  let U:=max (stageW (baseW f s) 7) (W+1)
  stageK (baseW f s) (baseK f s K) 7+L+invBill W+qUnit U+200*(3*U+3)^2+5

include hc hs cc cs hz hshort cz in
theorem slot_cost (r : Fraction×ℕ) (W L : ℕ) (wr : r.1.width≤W) (cr : r.2≤L) :
    (Q.slot z r).2≤slotBill f s K W L := by
  let U:=max (stageW (baseW f s) 7) (W+1)
  let a:=Q.point z (Q.u Q.focus)
  let b:=invQ r.1
  let c:=mulQ a.1 b.1
  have A:=Q.point_cost s K hc hs cc cs z hz hshort cz (Q.u Q.focus)
  have ac : a.2≤stageK (baseW f s) (baseK f s K) 7:=A.2
  have aw : a.1.width≤U:=A.1.trans (le_max_left ..)
  obtain ⟨bw,bc⟩:=inv_limits r.1 wr
  have bw' : b.1.width≤U:=bw.trans (le_max_right ..)
  have C:=mulQ_work a.1 b.1 aw bw'
  have cw:=raw_prod_width aw bw'
  have B:=(floorQ_limits c.1 cw).2
  change a.2+r.2+b.2+c.2+(floorQ c.1).2+5≤_
  change b.2≤_ at bc
  change c.2≤_ at C
  change _ ≤ stageK (baseW f s) (baseK f s K) 7+L+invBill W+qUnit U+200*(3*U+3)^2+5
  change (floorQ c.1).2≤200*(3*U+3)^2 at B
  omega

end CutTape
#print axioms CutTape.point_cost
end KiwiLean.R412.BitWork
