import KiwiLean.R412.SearchTerminalBalls
import KiwiLean.R412.RationalRanges

/-! True bounded minimum for the terminal random bump's wall. The finite
fence is read from measured Boolean membership; choosing no member gives
the exact cap. No infinite search and no numerical minimization oracle. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open scoped Classical
variable {n : ℕ}

def minTape (a b : Fraction) : Fraction×ℕ :=
  let q:=leQ a b
  (if q.1 then a else b,q.2+2)

theorem minTape_read {a b : Fraction} (ha : CertifiedTape a) (hb : CertifiedTape b) :
    (minTape a b).1.read=min a.read b.read := by
  unfold minTape;dsimp only
  split
  next h=>exact (min_eq_left ((leQ_read ha.1 hb.1).mp h)).symm
  next h=>exact (min_eq_right (le_of_not_ge (fun e=>h ((leQ_read ha.1 hb.1).mpr e)))).symm

theorem minTape_cert {a b : Fraction} (ha : CertifiedTape a) (hb : CertifiedTape b) :
    CertifiedTape (minTape a b).1 := by unfold minTape;dsimp only;split <;> assumption

def terminalWallScan (d : Fin n→Fraction×ℕ) (fence : Fin n→Bool×ℕ) (cap : Fraction) : List (Fin n)→Fraction×ℕ
  | []=>(cap,2)
  | x::xs=>
    let p:=d x
    let b:=fence x
    let a:=terminalWallScan d fence cap xs
    let q:=minTape p.1 a.1
    (if b.1 then q.1 else a.1,p.2+b.2+a.2+q.2+5)

/-- The scan satisfies the full order characterization, including an empty
fence and arbitrary finite lists with repeated vertices. -/
theorem terminalWallScan_spec (d : Fin n→Fraction×ℕ) (fence : Fin n→Bool×ℕ) (cap : Fraction)
    (hd : ∀ i,CertifiedTape (d i).1) (hc : CertifiedTape cap) (xs : List (Fin n)) :
    let q:=(terminalWallScan d fence cap xs).1
    CertifiedTape q ∧ ∀ t : ℚ,t≤q.read ↔ t≤cap.read ∧ ∀ x∈xs,(fence x).1=true→t≤(d x).1.read := by
  induction xs with
  | nil=>simp [terminalWallScan,hc]
  | cons x xs ih=>
    rcases ih with ⟨cert,H⟩
    by_cases h : (fence x).1=true
    · simp only [terminalWallScan,h,ite_true]
      refine ⟨minTape_cert (hd x) cert,?_⟩
      intro t
      rw [minTape_read (hd x) cert,le_min_iff,H]
      simp [h,and_left_comm]
    · simp only [terminalWallScan,h,Bool.false_eq_true,ite_false]
      refine ⟨cert,?_⟩
      intro t
      rw [H]
      simp [h]

def terminalWall (d : Fin n→Fraction×ℕ) (fence : Fin n→Bool×ℕ) (cap : Fraction) :=
  terminalWallScan d fence cap (List.finRange n)

theorem terminalWall_read (d : Fin n→Fin n→Fraction×ℕ) (fence : Fin n→Bool×ℕ) (cap : Fraction)
    (hd : ∀ i k,CertifiedTape (d i k).1) (hc : CertifiedTape cap) (x : Fin n) :
    (terminalWall (d x) fence cap).1.read= Bump.Exact.wallQ (fun i k=>(d i k).1.read)
      (Finset.univ.filter fun k=>(fence k).1=true) cap.read x := by
  classical
  let F:=Finset.univ.filter fun k=>(fence k).1=true
  obtain ⟨_,H⟩:=terminalWallScan_spec (d x) fence cap (hd x) hc (List.finRange n)
  have W (t : ℚ) : t≤Bump.Exact.wallQ (fun i k=>(d i k).1.read) F cap.read x ↔
    t≤cap.read ∧ ∀ k∈F,t≤(d x k).1.read := by
    unfold Bump.Exact.wallQ
    split
    · rw [le_min_iff,Finset.le_inf'_iff]
    · next hn=>have h : F=∅ := Finset.not_nonempty_iff_eq_empty.mp hn; simp [h]
  have E (t : ℚ) : t≤(terminalWall (d x) fence cap).1.read ↔ t≤Bump.Exact.wallQ (fun i k=>(d i k).1.read) F cap.read x := by
    rw [W]
    simpa [terminalWall,F] using H t
  exact le_antisymm ((E _).mp le_rfl) ((E _).mpr le_rfl)

theorem terminalWallScan_work (d : Fin n→Fraction×ℕ) (fence : Fin n→Bool×ℕ) (cap : Fraction)
    (W K : ℕ) (wd : ∀ x,(d x).1.width≤W) (wc : cap.width≤W)
    (cd : ∀ x,(d x).2≤K) (cf : ∀ x,(fence x).2≤K) (xs : List (Fin n)) :
    (terminalWallScan d fence cap xs).1.width≤W ∧
      (terminalWallScan d fence cap xs).2≤2+xs.length*(2*K+terminalCompareBill W+7) := by
  induction xs with
  | nil=>exact ⟨wc,by simp [terminalWallScan]⟩
  | cons x xs ih=>
    let a:=terminalWallScan d fence cap xs
    have H:=leQ_work (d x).1 a.1 (wd x) ih.1
    have Wmin : (minTape (d x).1 a.1).1.width≤W := by unfold minTape;dsimp only;split <;> first | exact wd x | exact ih.1
    constructor
    · change (if (fence x).1 then (minTape (d x).1 a.1).1 else a.1).width≤W
      split <;> first | exact Wmin | exact ih.1
    · change (d x).2+(fence x).2+a.2+(leQ (d x).1 a.1).2+2+5≤2+(xs.length+1)*(2*K+terminalCompareBill W+7)
      have p:=cd x;have q:=cf x;have r:=ih.2
      change a.2≤2+xs.length*(2*K+terminalCompareBill W+7) at r
      change (leQ (d x).1 a.1).2≤terminalCompareBill W at H
      rw [Nat.succ_mul];omega

#print axioms terminalWallScan_spec
#print axioms terminalWall_read
#print axioms terminalWallScan_work
end KiwiLean.R412.BitWork
