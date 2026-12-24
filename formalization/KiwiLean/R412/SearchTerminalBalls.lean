import KiwiLean.R412.SearchTapePathSums
import KiwiLean.R412.SearchTapeFiniteTests
import KiwiLean.R412.SearchFractionCompareCost
import KiwiLean.R412.GuardBalls

/-! Measured literal ball-density checks for an arbitrary report, including
rejected guesses. All radius comparisons and summations use encoded rational
words with actual bit costs; only the specification uses rational values. -/
set_option autoImplicit false
set_option maxHeartbeats 180000
namespace KiwiLean.R412.BitWork
open Adaptive
open scoped Classical

variable {n : ℕ}

def maxTape (a b : Fraction) : Fraction×ℕ :=
  let q:=leQ a b
  (if q.1 then b else a,q.2+2)

theorem maxTape_read {a b : Fraction} (ha : a.valid) (hb : b.valid) :
    (maxTape a b).1.read=max a.read b.read := by
  unfold maxTape; dsimp only
  split
  next h=>exact (max_eq_right ((leQ_read ha hb).mp h)).symm
  next h=>exact (max_eq_left (le_of_not_ge (fun e=>h ((leQ_read ha hb).mpr e)))).symm

theorem maxTape_cert {a b : Fraction} (ha : CertifiedTape a) (hb : CertifiedTape b) :
    CertifiedTape (maxTape a b).1 := by
  unfold maxTape; dsimp only; split <;> assumption

def terminalBallCell (d : Fin n→Fin n→Fraction×ℕ) (w : Fin n→Fraction×ℕ)
    (c : Fin n) (t : Fraction) (x : Fin n) : Fraction×ℕ :=
  let p:=d x c
  let q:=w x
  let v:=leQ p.1 t
  (if v.1 then q.1 else zeroTape,p.2+q.2+v.2+4)

theorem terminalBallCell_spec (d : Fin n→Fin n→Fraction×ℕ) (w : Fin n→Fraction×ℕ)
    (c : Fin n) {t : Fraction} (x : Fin n)
    (hd : CertifiedTape (d x c).1) (hw : CertifiedTape (w x).1) (ht : CertifiedTape t) :
    CertifiedTape (terminalBallCell d w c t x).1 ∧
      (terminalBallCell d w c t x).1.read=if (d x c).1.read≤t.read then (w x).1.read else 0 := by
  unfold terminalBallCell; dsimp only
  by_cases h : (leQ (d x c).1 t).1=true
  · simp only [h,ite_true,ite_eq_left ((leQ_read hd.1 ht.1).mp h)]
    exact ⟨hw,trivial⟩
  · have H : ¬(d x c).1.read≤t.read := fun e=>h ((leQ_read hd.1 ht.1).mpr e)
    simp [h,H,zeroTape_ok.1,show CertifiedTape zeroTape from certified_bits 0]

/-- The selected weights are tabulated once in an actual finite tape. -/
def terminalBallSum (d : Fin n→Fin n→Fraction×ℕ) (w : Fin n→Fraction×ℕ)
    (c : Fin n) (t : Fraction) : Fraction×ℕ :=
  let r:=tabulate (terminalBallCell d w c t)
  let a:=pathTotal r.1 (List.finRange n)
  (a.1,r.2+a.2+3)

theorem terminalBallSum_spec (d : Fin n→Fin n→Fraction×ℕ) (w : Fin n→Fraction×ℕ)
    (c : Fin n) {t : Fraction} (hd : ∀ x y,CertifiedTape (d x y).1)
    (hw : ∀ x,CertifiedTape (w x).1) (ht : CertifiedTape t) :
    CertifiedTape (terminalBallSum d w c t).1 ∧
    (terminalBallSum d w c t).1.read=∑ x with (d x c).1.read≤t.read,(w x).1.read := by
  let f:=terminalBallCell d w c t
  let r:=(tabulate f).1
  have hr : r.ok := by intro x; rw [fetch_tabulate]; exact (terminalBallCell_spec d w c x (hd x c) (hw x) ht).1
  have H := pathTotal_spec r hr (List.finRange n)
  constructor
  · exact H.1
  · change (pathTotal r (List.finRange n)).1.read=_
    rw [H.2]
    unfold cost
    rw [← List.sum_toFinset _ (List.nodup_finRange n)]
    simp only [List.toFinset_finRange,TapeRow.point, r,fetch_tabulate]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    change ((tabulate f).1.fetch x).1.read = _
    rw [fetch_tabulate]
    exact (terminalBallCell_spec d w c x (hd x c) (hw x) ht).2

def terminalBallJudge (d : Fin n→Fin n→Fraction×ℕ) (w : Fin n→Fraction×ℕ)
    (r B : Fraction) (c y : Fin n) : Bool×ℕ :=
  let z:=d y c
  let t:=maxTape r z.1
  let s:=terminalBallSum d w c t.1
  let a:=mulQ r s.1
  let b:=mulQ t.1 B
  let h:=leQ a.1 b.1
  (h.1,z.2+t.2+s.2+a.2+b.2+h.2+8)

theorem terminalBallJudge_read (d : Fin n→Fin n→Fraction×ℕ) (w : Fin n→Fraction×ℕ)
    {r B : Fraction} (c y : Fin n)
    (hd : ∀ x y,CertifiedTape (d x y).1) (hw : ∀ x,CertifiedTape (w x).1)
    (hr : CertifiedTape r) (_hB : CertifiedTape B) :
    (terminalBallJudge d w r B c y).1=true ↔
      let t:=max r.read (d y c).1.read
      r.read*(∑ x with (d x c).1.read≤t,(w x).1.read)≤t*B.read := by
  let t:=maxTape r (d y c).1
  let s:=terminalBallSum d w c t.1
  have ht:=maxTape_cert hr (hd y c)
  have hs:=terminalBallSum_spec d w c hd hw ht
  change (leQ (mulQ r s.1).1 (mulQ t.1 B).1).1=true ↔ _
  rw [leQ_read (mulQ_valid ..) (mulQ_valid ..),mulQ_read,mulQ_read,hs.2,maxTape_read hr.1 (hd y c).1]

def terminalVerifyBalls (d : Fin n→Fin n→Fraction×ℕ) (w : Fin n→Fraction×ℕ)
    (r B : Fraction) : Bool×ℕ :=
  everyQ (fun c=>everyQ (terminalBallJudge d w r B c) (List.finRange n)) (List.finRange n)

private theorem verifyBalls_def {X : Type*} [Fintype X] (d : X→X→ℚ) (w : X→ℚ) (r B : ℚ) :
    Perturbation.Exact.verifyBalls d w r B=true ↔
      ∀ c y : X, let t:=max r (d y c); r*(∑ x with d x c≤t,w x)≤t*B := by
  unfold Perturbation.Exact.verifyBalls
  exact decide_eq_true_iff

theorem terminalVerifyBalls_read (d : Fin n→Fin n→Fraction×ℕ) (w : Fin n→Fraction×ℕ)
    {r B : Fraction}
    (hd : ∀ x y,CertifiedTape (d x y).1) (hw : ∀ x,CertifiedTape (w x).1)
    (hr : CertifiedTape r) (hB : CertifiedTape B) :
    (terminalVerifyBalls d w r B).1=Perturbation.Exact.verifyBalls
      (fun x y=>(d x y).1.read) (fun x=>(w x).1.read) r.read B.read := by
  have H : Perturbation.Exact.verifyBalls (fun x y=>(d x y).1.read) (fun x=>(w x).1.read) r.read B.read=true ↔
      ∀ c y : Fin n, let t:=max r.read (d y c).1.read; r.read*(∑ x with (d x c).1.read≤t,(w x).1.read)≤t*B.read := by
    exact verifyBalls_def (fun x y=>(d x y).1.read) (fun x=>(w x).1.read) r.read B.read
  apply Bool.eq_iff_iff.mpr
  rw [H,terminalVerifyBalls,everyQ_true]
  simp only [everyQ_true,List.mem_finRange,true_implies,terminalBallJudge_read d w _ _ hd hw hr hB]

/-- Cost is polynomial in actual word widths and lookup cost; the selected
weights may be arbitrary signed rationals. -/
def terminalCompareBill (W : ℕ) := qUnit W+5*(3*W+2)+7

def terminalCellBill (W K : ℕ) := 2*K+terminalCompareBill W+4

def terminalBallBill (n s W K : ℕ) :=
  1+n*(terminalCellBill W K+3)+(n+1)*(n+2)+3 +
  (2+n*(2*n+qUnit (pathWidth s n)+6))+3

theorem terminalBallSum_work (d : Fin n→Fin n→Fraction×ℕ) (w : Fin n→Fraction×ℕ)
    (c : Fin n) (t : Fraction) (s W K : ℕ)
    (hd : ∀ x y,CertifiedTape (d x y).1) (hw : ∀ x,CertifiedTape (w x).1)
    (ht : CertifiedTape t) (hshort : ∀ x,Short s (w x).1.read)
    (wd : ∀ x y,(d x y).1.width≤W) (wt : t.width≤W)
    (cd : ∀ x y,(d x y).2≤K) (cw : ∀ x,(w x).2≤K) :
    (terminalBallSum d w c t).1.width≤pathWidth s n ∧
      (terminalBallSum d w c t).2≤terminalBallBill n s W K := by
  let f:=terminalBallCell d w c t
  let r:=(tabulate f).1
  have hr : r.ok := by intro x;rw [fetch_tabulate];exact (terminalBallCell_spec d w c x (hd x c) (hw x) ht).1
  have hs : ∀x,Short s (r.point x) := by
    intro x
    change Short s (r.fetch x).1.read
    rw [fetch_tabulate,(terminalBallCell_spec d w c x (hd x c) (hw x) ht).2]
    split
    · exact hshort x
    · exact Short.zero
  have hf (x : Fin n) : (f x).2≤terminalCellBill W K := by
    have H:=leQ_work (d x c).1 t (wd x c) wt
    change (d x c).2+(w x).2+(leQ (d x c).1 t).2+4≤_
    unfold terminalCellBill terminalCompareBill
    have hdC:=cd x c
    have hwC:=cw x
    omega
  have A:=tabulate_work f (terminalCellBill W K) hf
  have B:=pathTotal_work r hr hs (List.finRange n) (by simp : (List.finRange n).length≤n)
  have P:=pathTotal_spec r hr (List.finRange n)
  have H := path_window r.point hs (List.finRange n) (by simp : (List.finRange n).length≤n)
  constructor
  · change (pathTotal r (List.finRange n)).1.width≤_
    exact P.1.2 _ (P.2 ▸ H)
  · change (tabulate f).2+(pathTotal r (List.finRange n)).2+3≤_
    rw [List.length_finRange] at B
    unfold terminalBallBill;omega

def terminalJudgeBill (n s W K : ℕ) :=
  let U:=max W (pathWidth s n)
  K+terminalCompareBill W+2+terminalBallBill n s W K+2*qUnit U+
    terminalCompareBill (3*U+1)+8

theorem terminalBallJudge_work (d : Fin n→Fin n→Fraction×ℕ) (w : Fin n→Fraction×ℕ)
    (r B : Fraction) (c y : Fin n) (s W K : ℕ)
    (hd : ∀ x y,CertifiedTape (d x y).1) (hw : ∀ x,CertifiedTape (w x).1)
    (hr : CertifiedTape r) (_hB : CertifiedTape B) (hshort : ∀ x,Short s (w x).1.read)
    (wd : ∀ x y,(d x y).1.width≤W) (wr : r.width≤W) (wB : B.width≤W)
    (cd : ∀ x y,(d x y).2≤K) (cw : ∀ x,(w x).2≤K) :
    (terminalBallJudge d w r B c y).2≤terminalJudgeBill n s W K := by
  let t:=maxTape r (d y c).1
  let z:=terminalBallSum d w c t.1
  let U:=max W (pathWidth s n)
  have ht:=maxTape_cert hr (hd y c)
  have wt : t.1.width≤W := by dsimp [t,maxTape];split <;> first | exact wr | exact wd y c
  have ct : t.2≤terminalCompareBill W+2 := by
    change (leQ r (d y c).1).2+2≤_; exact Nat.add_le_add_right (leQ_work r _ wr (wd y c)) 2
  obtain ⟨wz,cz⟩:=terminalBallSum_work d w c t.1 s W K hd hw ht hshort wd wt cd cw
  have rw' := wr.trans (le_max_left W (pathWidth s n))
  have bw' := wB.trans (le_max_left W (pathWidth s n))
  have tw' := wt.trans (le_max_left W (pathWidth s n))
  have zw' := wz.trans (le_max_right W (pathWidth s n))
  have A:=mulQ_work r z.1 rw' zw'
  have C:=mulQ_work t.1 B tw' bw'
  have aw:=raw_prod_width rw' zw'
  have bw:=raw_prod_width tw' bw'
  have E := leQ_work (mulQ r z.1).1 (mulQ t.1 B).1 aw bw
  change (d y c).2+t.2+z.2+(mulQ r z.1).2+(mulQ t.1 B).2+
    (leQ (mulQ r z.1).1 (mulQ t.1 B).1).2+8≤_
  dsimp only [terminalJudgeBill]
  change _ ≤ K+terminalCompareBill W+2+terminalBallBill n s W K+2*qUnit U+terminalCompareBill (3*U+1)+8
  change z.2≤_ at cz
  change (leQ (mulQ r z.1).1 (mulQ t.1 B).1).2≤terminalCompareBill (3*U+1) at E
  change (mulQ r z.1).2≤qUnit U at A
  change (mulQ t.1 B).2≤qUnit U at C
  have hdC:=cd y c
  omega

theorem terminalVerifyBalls_work (d : Fin n→Fin n→Fraction×ℕ) (w : Fin n→Fraction×ℕ)
    (r B : Fraction) (s W K : ℕ)
    (hd : ∀ x y,CertifiedTape (d x y).1) (hw : ∀ x,CertifiedTape (w x).1)
    (hr : CertifiedTape r) (hB : CertifiedTape B) (hshort : ∀ x,Short s (w x).1.read)
    (wd : ∀ x y,(d x y).1.width≤W) (wr : r.width≤W) (wB : B.width≤W)
    (cd : ∀ x y,(d x y).2≤K) (cw : ∀ x,(w x).2≤K) :
    (terminalVerifyBalls d w r B).2≤1+n*((1+n*(terminalJudgeBill n s W K+3))+3) := by
  let f (c : Fin n):=everyQ (terminalBallJudge d w r B c) (List.finRange n)
  have C (c : Fin n) := (finiteQ_charge _ (List.finRange n) (terminalJudgeBill n s W K)
    (fun y _=>terminalBallJudge_work d w r B c y s W K hd hw hr hB hshort wd wr wB cd cw)).1
  change (everyQ f (List.finRange n)).2≤_
  have H := (finiteQ_charge f (List.finRange n) (1+n*(terminalJudgeBill n s W K+3))
    (fun c _=>by simpa only [List.length_finRange] using C c)).1
  simpa only [List.length_finRange] using H

#print axioms terminalVerifyBalls_work

#print axioms terminalBallSum_spec
#print axioms terminalVerifyBalls_read
end KiwiLean.R412.BitWork
