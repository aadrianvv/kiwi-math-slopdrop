import KiwiLean.R412.SearchTapePerceptron
import KiwiLean.R412.SearchLPTapeDot

/-! No caller-supplied per-iteration width assumptions: the feasibility
loop itself supplies a common dyadic bound on *all* numbers entering
the stored boolean-tape pass, even when no feasible point will be found. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Finset Adaptive Adaptive.Rescale
variable {ι : Type} {m B L T j : ℕ} {a : ι→Point m}

def passWidth (m B T : ℕ) := B+B+(m+(1+(T+1)))+1

theorem prefix_limits (H : Ready a B) (o : List ι) (hj : j≤T)
    (u r : TapeRow m) (i : ι) (hu : u.point=(run (fun t => normalized L (a t)) o j).1)
    (hr : r.point=normalized L (a i)) (uv : u.ok) (rv : r.ok) :
    let w := passWidth m B T
    (∀k,(r.fetch k).1.width≤w ∧ (u.fetch k).1.width≤w) ∧
      ∀ S : Finset (Fin m),Within w (∑k∈S,r.point k*u.point k) := by
  intro w
  constructor
  · intro k
    obtain ⟨A,C⟩ := H.operands (L:=L) o hj i k
    constructor
    · apply (rv k).2 w
      change Within (passWidth m B T) (r.point k)
      rw [hr]
      exact (A.mono (show B+1≤B+B+(m+(1+(T+1))) by omega)).within
    · apply (uv k).2 w
      change Within (passWidth m B T) (u.point k)
      rw [hu]
      exact (C.mono (show B+(T+1)≤B+B+(m+(1+(T+1))) by omega)).within
  intro S; rw [hr,hu]; exact (H.comparisons o L hj i S).within

def startPass (m : ℕ) := 1+m*4+(m+1)*(m+2)+3+1
def addCost (m w : ℕ) := 1+m*(4*m+qUnit w+10)+(m+1)*(m+2)+3
def passBill (m R B T : ℕ) :=
  let w := passWidth m B T
  (1+R*(probeCost m w+4))+addCost m w+4

theorem encoded_pass_work (H : Ready a B) (ls : List (ι×TapeRow m))
    (rows : AlignedRows (fun i => normalized L (a i)) ls) (j : ℕ) (hj : j≤T) :
    (passTape ls j).2≤startPass m + j*passBill m ls.length B T := by
  induction j with
  | zero =>
    have Z := tabulate_work (m:=m) (fun _ => (zeroTape,1)) 1 (fun _ => le_rfl)
    change (zrow m).2+1≤startPass m+0*_; simp only [Nat.zero_mul,Nat.add_zero]
    exact Nat.add_le_add_right Z 1
  | succ j ih =>
    let w := passWidth m B T
    let p := passTape ls j
    let o := ls.map Prod.fst
    have old : p.2≤startPass m+j*passBill m ls.length B T := ih (by omega)
    have V := pass_read (fun i => normalized L (a i)) ls rows j
    change p.1.1.ok ∧ p.1.1.point=(run (fun i => normalized L (a i)) o j).1 ∧ _ at V
    have h' : j≤T := by omega
    have test (u) (mem : u∈ls) : (badTest u.2 p.1.1).2≤probeCost m w := by
      have C := prefix_limits H o h' p.1.1 u.2 u.1 V.2.1 (rows u mem).1 V.1 (rows u mem).2
      exact badTest_work _ _ w (by unfold w passWidth; omega) C.1 C.2
    let b := firstRow p.1.1 ls
    have bw : b.2≤1+ls.length*(probeCost m w+4) := firstRow_cost _ _ _ test
    have add (u) (mem : u∈ls) : (addRow u.2 p.1.1).2≤addCost m w := by
      have C := prefix_limits H o h' p.1.1 u.2 u.1 V.2.1 (rows u mem).1 V.1 (rows u mem).2
      exact addRow_work _ _ _ C.1
    rw [passTape,show (j+1)*passBill m ls.length B T=j*passBill m ls.length B T+passBill m ls.length B T from Nat.succ_mul ..]
    cases hb : b.1 with
    | none =>
      change p.2+b.2+2≤startPass m+(j*passBill m ls.length B T+((1+ls.length*(probeCost m w+4))+addCost m w+4))
      omega
    | some u =>
      have ax := add u (firstRow_mem _ _ hb)
      change p.2+b.2+(addRow u.2 p.1.1).2+4≤startPass m+(j*passBill m ls.length B T+((1+ls.length*(probeCost m w+4))+addCost m w+4))
      omega

#print axioms encoded_pass_work
end KiwiLean.R412.BitWork
